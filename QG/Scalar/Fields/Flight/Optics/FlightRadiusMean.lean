import QG.Scalar.Measurements.NullFaces.Flux.SeedEvenEnergyMean
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Uniform radial derivatives of the weighted unit-interval mean. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Fields

open private flatFaceRayScale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiRadial

set_option autoImplicit false

/-- Differentiating the weighted radius mean increases the power of its
integration variable. Each derivative retains the same uniform bound on
the entire closed radial cut. -/
theorem flight_radius_mean {R : ℝ} (hR : 0 < R) (p : ℕ)
    {f : ℝ → ℝ} (hf : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 6 f r)
    {A : ℝ} (hA : ∀ r ∈ Icc 0 R, ∀ m : ℕ, m ≤ 6 → |iteratedDeriv m f r| ≤ A) :
    ∀ r ∈ Icc 0 R, ContDiffAt ℝ 6 (seedTraceRadiusMean p f) r ∧
      ∀ m : ℕ, m ≤ 6 → |iteratedDeriv m (seedTraceRadiusMean p f) r| ≤ A := by
  have hRegular {g : ℝ → ℝ} {r : ℝ} {m k : ℕ} (hg : ContDiffAt ℝ 6 g r)
      (hmk : k + m ≤ 6) : ContDiffAt ℝ k (iteratedDeriv m g) r := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm.contDiff.contDiffAt).comp r
      (hg.iteratedFDeriv_right (by exact_mod_cast hmk))
  have hScale (r : ℝ) (hr : r ∈ Icc 0 R) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      t * r ∈ Icc 0 R :=
    ⟨mul_nonneg ht.1 hr.1, (mul_le_of_le_one_left hr.1 ht.2).trans hr.2⟩
  let integrand (m : ℕ) (r t : ℝ) := t^(p+m) * iteratedDeriv m f (t*r)
  let mean (m : ℕ) := seedTraceRadiusMean (p+m) (iteratedDeriv m f)
  have hMeanIntegral (m : ℕ) (r : ℝ) : mean m r = ∫ t in (0:ℝ)..1, integrand m r t := by
    simp only [mean, seedTraceRadiusMean, flatFaceRayMean, flatFaceRayScale, smul_eq_mul, integrand]
  have hInt (m : ℕ) (hm : m ≤ 6) (r : ℝ) (hr : r ∈ Icc 0 R) :
      IntervalIntegrable (integrand m r) volume 0 1 := by
    have hCont : ContinuousOn (iteratedDeriv m f) (Icc 0 R) :=
      fun x hx => (hRegular (k := 0) (hf x hx) (by simpa only [zero_add] using hm)).continuousAt.continuousWithinAt
    have hIntegrand : ContinuousOn (integrand m r) (Icc (0:ℝ) 1) :=
      (continuousOn_id.pow (p+m)).mul (hCont.comp
        (continuous_id.mul continuous_const).continuousOn (fun t ht => hScale r hr t ht))
    exact hIntegrand.intervalIntegrable_of_Icc zero_le_one
  have hUnit : uIoc (0:ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have hDerivative (m : ℕ) (hm : m+1 ≤ 6) (r : ℝ) (hr : r ∈ Ioo 0 R) :
      HasDerivAt (mean m) (mean (m+1) r) r := by
    have hNear : ∀ᶠ s in 𝓝 r, s ∈ Ioo 0 R := isOpen_Ioo.eventually_mem hr
    have hMeas (j : ℕ) (hj : j ≤ 6) (s : ℝ) (hs : s ∈ Ioo 0 R) :
        AEStronglyMeasurable (integrand j s) (volume.restrict (uIoc (0:ℝ) 1)) :=
      (intervalIntegrable_iff.mp (hInt j hj s (Ioo_subset_Icc_self hs))).aestronglyMeasurable
    have hDeriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := integrand m) (F' := integrand (m+1)) (bound := fun _ => A) (s := Ioo 0 R) hNear
      (hNear.mono fun s hs => hMeas m (by omega) s hs)
      (hInt m (by omega) r (Ioo_subset_Icc_self hr)) (hMeas (m+1) hm r hr) ?_
      intervalIntegrable_const ?_).2
    · rw [← hMeanIntegral (m+1) r] at hDeriv
      exact hDeriv.congr_of_eventuallyEq (.of_forall (hMeanIntegral m))
    · refine .of_forall fun t ht s hs => ?_
      have ht' := hUnit ht
      have hts := hScale s (Ioo_subset_Icc_self hs) t ht'
      change ‖t^(p+(m+1)) * iteratedDeriv (m+1) f (t*s)‖ ≤ A
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg ht'.1 _), Real.norm_eq_abs]
      exact (mul_le_mul (pow_le_one₀ ht'.1 ht'.2) (hA _ hts (m+1) hm)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul A)
    · refine .of_forall fun t ht s hs => ?_
      have hts := hScale s (Ioo_subset_Icc_self hs) t (hUnit ht)
      have hReg := hRegular (m := m) (k := 1) (hf _ hts) (by omega)
      have hd : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m+1) f (t*s)) (t*s) := by
        rw [iteratedDeriv_succ]
        exact (hReg.differentiableAt one_ne_zero).hasDerivAt
      have hLine : HasDerivAt (fun x : ℝ => t*x) t s := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul t
      convert (hd.comp s hLine).const_mul (t^(p+m)) using 1
      · rfl
      · simp only [integrand, Nat.add_succ, pow_succ]
        ring
  have hFormula (m : ℕ) (hm : m ≤ 6) :
      EqOn (iteratedDeriv m (seedTraceRadiusMean p f)) (mean m) (Ioo 0 R) := by
    induction m with
    | zero =>
      intro r _
      simp only [mean, iteratedDeriv_zero, Nat.add_zero]
    | succ m ih =>
      intro r hr
      have hEq : iteratedDeriv m (seedTraceRadiusMean p f) =ᶠ[𝓝 r] mean m :=
        (isOpen_Ioo.eventually_mem hr).mono (ih (by omega))
      rw [iteratedDeriv_succ, hEq.deriv_eq]
      exact (hDerivative m hm r hr).deriv
  have hSmooth (r : ℝ) (hr : r ∈ Icc 0 R) :
      ContDiffAt ℝ 6 (seedTraceRadiusMean p f) r :=
    (seedEvenEnergy_mean_jet hr hf).1
  intro r hr
  refine ⟨hSmooth r hr, fun m hm => ?_⟩
  have hLeft : ContinuousOn (iteratedDeriv m (seedTraceRadiusMean p f)) (Icc 0 R) :=
    fun s hs => (hRegular (k := 0) (hSmooth s hs) (by simpa only [zero_add] using hm)).continuousAt.continuousWithinAt
  have hRight : ContinuousOn (mean m) (Icc 0 R) := by
    intro s hs
    have hsmooth := (seedEvenEnergy_mean_jet (p := p+m) (m := 0) hs
      (fun x hx => hRegular (k := 0) (hf x hx) (by simpa only [zero_add] using hm))).1
    exact hsmooth.continuousAt.continuousWithinAt
  have hClosed := (hFormula m hm).of_subset_closure hLeft hRight Ioo_subset_Icc_self
    (by rw [closure_Ioo hR.ne])
  rw [hClosed hr, ← Real.norm_eq_abs]
  exact seedEvenEnergy_mean_bound hr (fun x hx => by simpa only [Real.norm_eq_abs] using hA x hx m hm)

end QG.Scalar.Fields
