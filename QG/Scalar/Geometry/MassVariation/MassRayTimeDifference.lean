import QG.Scalar.Geometry.MassVariation.MassRayEnvelope
import QG.Scalar.Geometry.Dirichlet.PerturbSobolev
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Lebesgue L² bounds for normalized finite time differences. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel

set_option maxHeartbeats 1200000

def timeQuotient (F : ℝ → Space3 → ℝ) (h t : ℝ) (x : Space3) : ℝ :=
  (F (t + h) x - F t x) / h

private theorem lpNorm_integral_unitInterval_le
    (F : ℝ → Space3 → ℝ)
    (hc : ContinuousOn (fun p : ℝ × Space3 => F p.1 p.2) (Icc 0 1 ×ˢ (univ : Set Space3)))
    {C : ℝ} (hC : 0 ≤ C)
    (hslice : ∀ s ∈ Icc (0 : ℝ) 1, MemLp (F s) 2 volume ∧ lpNorm (F s) 2 volume ≤ C) :
    MemLp (fun x => ∫ s in Icc (0 : ℝ) 1, F s x) 2 volume ∧
      lpNorm (fun x => ∫ s in Icc (0 : ℝ) 1, F s x) 2 volume ≤ C := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  let G (x : Space3) := ∫ s, F s x ∂ν
  let R (x : Space3) := ∫ s, (F s x)^2 ∂ν
  have hν : ν univ = 1 := by simp [ν]
  have hνr : ν.real univ = 1 := by simp [measureReal_def, hν]
  let _ : NeZero ν := ⟨fun he => by simp [he] at hν⟩
  have hm : AEStronglyMeasurable (fun p : ℝ × Space3 => F p.1 p.2) (ν.prod volume) := by
    dsimp only [ν]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hc.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hf := memLp_two_prod_of_uniform_slice ENNReal.ofReal_lt_top hm fun s hs => by
    obtain ⟨hmem, hbound⟩ := hslice s hs
    exact ⟨hmem, by simpa only [← ofReal_lpNorm hmem] using ENNReal.ofReal_le_ofReal hbound⟩
  have hsq : Integrable (fun p : ℝ × Space3 => (F p.1 p.2)^2) (ν.prod volume) :=
    (memLp_two_iff_integrable_sq hm).mp hf
  have hR : Integrable R volume := hsq.integral_prod_right
  have hG : AEStronglyMeasurable G volume := hm.prod_swap.integral_prod_right'
  have hJ : ∀ᵐ x ∂volume, (G x)^2 ≤ R x := by
    have hcv : ConvexOn ℝ (univ : Set ℝ) (fun z : ℝ => ‖z‖ ^ (2 : ℕ)) :=
      (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
    filter_upwards [hm.prodMk_right, hsq.prod_left_ae] with x hmeas hi
    have hLp := (memLp_two_iff_integrable_sq hmeas).mpr hi
    have hnorm : Integrable (fun s => ‖F s x‖ ^ (2 : ℕ)) ν := by
      simpa only [Real.norm_eq_abs, sq_abs] using hi
    have hj := hcv.map_average_le (continuous_norm.pow 2).continuousOn isClosed_univ
      (.of_forall fun _ => mem_univ _) (hLp.integrable (by norm_num)) hnorm
    simpa only [G, R, average_eq, hνr, inv_one, one_smul, Real.norm_eq_abs, sq_abs] using hj
  have hGsq : Integrable (fun x => (G x)^2) volume :=
    hR.mono' (hG.pow 2) (hJ.mono fun x hx => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx)
  have hMem := (memLp_two_iff_integrable_sq hG).mpr hGsq
  refine ⟨hMem, le_of_sq_le_sq ?_ hC⟩
  change lpNorm G 2 volume ^ 2 ≤ C^2
  rw [lpNorm_two_sq hG]
  calc
    _ ≤ ∫ x, R x := integral_mono_ae hGsq hR hJ
    _ = ∫ s, ∫ x, (F s x)^2 ∂volume ∂ν :=
      (integral_integral_swap (f := fun s x => (F s x)^2) hsq).symm
    _ ≤ ∫ _ : ℝ, C^2 ∂ν := by
      apply integral_mono_ae hsq.integral_prod_left (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      obtain ⟨hmem, hbound⟩ := hslice s hs
      rw [← lpNorm_two_sq hmem.aestronglyMeasurable]
      exact pow_le_pow_left₀ lpNorm_nonneg hbound 2
    _ = C^2 := by simp only [integral_const, hνr, one_smul]

private theorem timeQuotient_eq_integral
    {F D : ℝ → Space3 → ℝ} {t h : ℝ} (hh : h ≠ 0) (x : Space3)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (F · x) (D (t + h*s) x) (t + h*s))
    (hc : ContinuousOn (fun s : ℝ => D (t + h*s) x) (Icc 0 1)) :
    timeQuotient F h t x = ∫ s in Icc (0 : ℝ) 1, D (t + h*s) x := by
  have hhc : ContinuousOn (fun s : ℝ => h * D (t + h*s) x) (Icc 0 1) := continuousOn_const.mul hc
  have hI := hhc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hder (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => F (t + h*u) x) (h * D (t+h*s) x) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have ha : HasDerivAt (fun u : ℝ => t + h*u) h s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul h).const_add t
    simpa only [Function.comp_def, mul_comm h] using (hd s hs).comp s ha
  have hf : (∫ s in (0 : ℝ)..1, h * D (t + h*s) x) = F (t+h) x - F t x := by
    simpa only [mul_one, mul_zero, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder hI
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at hf
  change (F (t+h) x - F t x) / h = _
  exact (div_eq_iff hh).mpr (by rw [mul_comm, hf])

/-- Uniform spatial L² bounds for the actual time derivative persist for
the normalized finite difference along a full time segment. -/
theorem timeQuotient_memLp_bound
    {F D : ℝ → Space3 → ℝ} {I : Set ℝ} {C t h : ℝ} (hC : 0 ≤ C) (hh : h ≠ 0)
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, t + h*s ∈ I)
    (hd : ∀ τ ∈ I, ∀ x, HasDerivAt (F · x) (D τ x) τ)
    (hc : ContinuousOn (fun p : ℝ × Space3 => D p.1 p.2) (I ×ˢ (univ : Set Space3)))
    (hb : ∀ τ ∈ I, MemLp (D τ) 2 volume ∧ lpNorm (D τ) 2 volume ≤ C) :
    MemLp (timeQuotient F h t) 2 volume ∧ lpNorm (timeQuotient F h t) 2 volume ≤ C := by
  let T (p : ℝ × Space3) : ℝ × Space3 := (t + h*p.1,p.2)
  have hT : Continuous T := (continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd
  have hm : MapsTo T (Icc 0 1 ×ˢ (univ : Set Space3)) (I ×ˢ (univ : Set Space3)) :=
    fun p hp => ⟨ht p.1 hp.1, hp.2⟩
  have hc' : ContinuousOn (fun p : ℝ × Space3 => D (t+h*p.1) p.2)
      (Icc 0 1 ×ˢ (univ : Set Space3)) := hc.comp hT.continuousOn hm
  have he : timeQuotient F h t = fun x => ∫ s in Icc (0 : ℝ) 1, D (t + h*s) x := by
    funext x
    apply timeQuotient_eq_integral hh x (fun s hs => hd _ (ht s hs) x)
    exact hc'.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, mem_univ x⟩)
  rw [he]
  exact lpNorm_integral_unitInterval_le _ hc' hC fun s hs => hb _ (ht s hs)

theorem timeQuotient_hasDerivAt {F D : ℝ → Space3 → ℝ} {t h : ℝ} {x : Space3}
    (h₀ : HasDerivAt (F · x) (D t x) t)
    (h₁ : HasDerivAt (F · x) (D (t+h) x) (t+h)) :
    HasDerivAt (timeQuotient F h · x) (timeQuotient D h t x) t := by
  have hpos := h₁.comp t ((hasDerivAt_id' t).add_const h)
  simpa only [timeQuotient, Function.comp_def, mul_one, Pi.sub_apply] using
    (hpos.sub h₀).div_const h

/-- The iterated finite difference has the same uniform spatial L² bound
as the second time derivative on the union of its shifted segments. -/
theorem timeQuotient_two_memLp_bound
    {F D E : ℝ → Space3 → ℝ} {I : Set ℝ} {C t h : ℝ} (hC : 0 ≤ C) (hh : h ≠ 0)
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, t + h*s + h*u ∈ I)
    (hD : ∀ τ ∈ I, ∀ x, HasDerivAt (F · x) (D τ x) τ)
    (hE : ∀ τ ∈ I, ∀ x, HasDerivAt (D · x) (E τ x) τ)
    (hcD : ContinuousOn (fun p : ℝ × Space3 => D p.1 p.2) (I ×ˢ (univ : Set Space3)))
    (hcE : ContinuousOn (fun p : ℝ × Space3 => E p.1 p.2) (I ×ˢ (univ : Set Space3)))
    (hb : ∀ τ ∈ I, MemLp (E τ) 2 volume ∧ lpNorm (E τ) 2 volume ≤ C) :
    MemLp (timeQuotient (timeQuotient F h) h t) 2 volume ∧
      lpNorm (timeQuotient (timeQuotient F h) h t) 2 volume ≤ C := by
  let J := {τ : ℝ | ∀ u ∈ Icc (0 : ℝ) 1, τ + h*u ∈ I}
  have h₀ (τ : ℝ) (hτ : τ ∈ J) : τ ∈ I := by
    simpa only [mul_zero, add_zero] using hτ 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ (τ : ℝ) (hτ : τ ∈ J) : τ + h ∈ I := by
    simpa only [mul_one] using hτ 1 (right_mem_Icc.mpr zero_le_one)
  have hder (τ : ℝ) (hτ : τ ∈ J) (x : Space3) :
      HasDerivAt (timeQuotient F h · x) (timeQuotient D h τ x) τ :=
    timeQuotient_hasDerivAt (hD τ (h₀ τ hτ) x) (hD (τ+h) (h₁ τ hτ) x)
  have hs : ContinuousOn (fun p : ℝ × Space3 => D (p.1 + h) p.2) (J ×ˢ (univ : Set Space3)) := by
    let T (p : ℝ × Space3) : ℝ × Space3 := (p.1 + h,p.2)
    have hT : Continuous T := (continuous_fst.add continuous_const).prodMk continuous_snd
    exact hcD.comp hT.continuousOn (fun p hp => ⟨h₁ p.1 hp.1, hp.2⟩)
  have hc : ContinuousOn (fun p : ℝ × Space3 => timeQuotient D h p.1 p.2)
      (J ×ˢ (univ : Set Space3)) :=
    (hs.sub (hcD.mono (Set.prod_mono (fun _ hx => h₀ _ hx) (fun _ hx => hx)))).div_const h
  exact timeQuotient_memLp_bound hC hh (I := J) ht hder hc
    fun τ hτ => timeQuotient_memLp_bound hC hh hτ hE hcE hb


end QG.Scalar.Geometry.Dirichlet
