import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Operators.StrongUnitaryComparison

/-! Signed Stone comparison on a phase-corrected displaced reference column. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

set_option autoImplicit false

variable {H : Hilbert} {K : Spectrum H} {U : ℝ → Unitary H H} {κ : ℝ}

private theorem idealColour_zero (hU : ∀ s u, U s u = K.bounded (wave (κ*s)) u)
    (u : H.E) : U 0 u = u := by
  rw [hU, mul_zero, waveZero, boundedOne]

private theorem idealColour_continuous (hU : ∀ s u, U s u = K.bounded (wave (κ*s)) u)
    (u : H.E) : Continuous (fun s => U s u) := by
  simp_rw [hU]
  exact continuousBoundedOrbit K u (f := fun s => wave (κ*s))
    (by unfold Function.uncurry wave; fun_prop) zero_le_one fun s e => (waveNorm (κ*s) e).le

/-- The physical spectral parameter is retained in the derivative. In the
old-colour group it is `κ = -1/ℏ`. -/
theorem idealColour_orbit (hκ : κ ≠ 0)
    (hU : ∀ s u, U s u = K.bounded (wave (κ*s)) u)
    {u y : H.E} (hy : Graph K.operator u y) (s : ℝ) :
    Graph K.operator (U s u) (U s y) ∧
    HasDerivAt (fun t => U t u) (κ • (Complex.I • U s y)) s := by
  let W (t : ℝ) := U (t/κ)
  have hW (t : ℝ) (v : H.E) : W t v = K.bounded (wave t) v := by
    change U (t/κ) v = _
    rw [hU, show κ*(t/κ) = t by field_simp]
  have hEq (t : ℝ) : W (κ*t) = U t := by
    dsimp only [W]
    rw [mul_comm, mul_div_cancel_right₀ _ hκ]
  obtain ⟨hGraph, hDeriv⟩ := stoneAlong (stoneOfGroup K hW) hy (κ*s)
  refine ⟨by simpa only [hEq] using hGraph, ?_⟩
  simpa only [Function.comp_def, hEq, smul_eq_mul, mul_one] using
    hDeriv.scomp s ((hasDerivAt_id' s).const_mul κ)

/-- Compare the actual group against a differentiable reference column on
either signed interval. The norm estimate uses the derivative bound, and
the signed integral identity uses integrability of the transported defect. -/
theorem idealColour_signed_defect (hκ : κ ≠ 0)
    (hU : ∀ s u, U s u = K.bounded (wave (κ*s)) u)
    {v a e : ℝ → H.E} (t : ℝ)
    (hGraph : ∀ s ∈ uIcc 0 t, Graph K.operator (v s) (a s))
    (hDeriv : ∀ s ∈ uIcc 0 t,
      HasDerivAt v (κ • (Complex.I • a s) + e s) s) :
    (IntervalIntegrable (fun s => U (t-s) (e s)) volume 0 t →
      v t - U t (v 0) = ∫ s in 0..t, U (t-s) (e s)) ∧
    (∀ {M : ℝ}, (∀ s ∈ uIcc 0 t, ‖e s‖ ≤ M) →
      ‖v t - U t (v 0)‖ ≤ M * |t|) := by
  let f (s : ℝ) := U (t-s) (v s)
  let d (s : ℝ) := U (t-s) (e s)
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt f (d s) s := by
    have hTime : HasDerivAt (fun q : ℝ => t-q) (-1) s :=
      (hasDerivAt_id' s).const_sub t
    have hOrbit := (idealColour_orbit hκ hU (hGraph s hs) (t-s)).2.scomp s hTime
    have hcont (w : H.E) : ContinuousAt (fun q => U (t-q) w) s :=
      ((idealColour_continuous hU w).comp (by fun_prop)).continuousAt
    have h := response_moving_clock_deriv (fun q => U (t-q)) hcont (hDeriv s hs) hOrbit
    change HasDerivAt f ((-1 : ℝ) • (κ • (Complex.I • U (t-s) (a s))) +
      U (t-s) (κ • (Complex.I • a s) + e s)) s at h
    simpa only [d, neg_smul, one_smul, map_add, map_smul,
      map_real_smul (U (t-s)) (U (t-s)).continuous, neg_add_cancel_left] using h
  have hEnd : f t = v t := by simp only [f, sub_self, idealColour_zero hU]
  have hStart : f 0 = U t (v 0) := by simp only [f, sub_zero]
  constructor
  · intro hInt
    have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hInt).symm
    rwa [hEnd, hStart] at h
  · intro M hM
    have hdNorm (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖d s‖ ≤ M := by
      simpa only [d, LinearIsometryEquiv.norm_map] using hM s hs
    rw [← hEnd, ← hStart]
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hd hdNorm
      simpa only [sub_zero, abs_of_nonneg ht] using
        norm_image_sub_le_of_norm_deriv_le_segment'
          (fun s hs => (hd s hs).hasDerivWithinAt)
          (fun s hs => hdNorm s (Ico_subset_Icc_self hs)) t (right_mem_Icc.mpr ht)
    · rw [uIcc_of_ge ht] at hd hdNorm
      rw [norm_sub_rev, abs_of_nonpos ht]
      simpa only [zero_sub] using
        norm_image_sub_le_of_norm_deriv_le_segment'
          (fun s hs => (hd s hs).hasDerivWithinAt)
          (fun s hs => hdNorm s (Ico_subset_Icc_self hs)) 0 (right_mem_Icc.mpr ht)

/-- Differentiating the phase-corrected reference adds the signed action
derivative to the scalar ordinary Weyl term on the current column. -/
theorem idealColour_reference_derivative (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {X : ℝ → Amp} {g : Amp} (hX : ∀ s, Amplitude (X s))
    (hXw : ∀ s, Amplitude (weightAmp (labelWeight 1) (X s)))
    (hg : Amplitude g) (hgw : Amplitude (weightAmp (labelWeight 1) g))
    {t : ℝ} (hXd : HasDerivAt (fun s => ampLp (X s)) (ampLp g) t)
    (hXwd : HasDerivAt (fun s => ampLp (weightAmp (labelWeight 1) (X s)))
      (ampLp (weightAmp (labelWeight 1) g)) t)
    {θ : ℝ → ℝ} {θ' : ℝ} (hθ : HasDerivAt θ θ' t)
    {v : ℝ → H.E} {v' z y : H.E} (hv : HasDerivAt v v' t)
    (hz : Graph ((S.fock h).energy.power 1) (v t) z)
    {A : Spectrum H} (hA : Stone A (fun s => S.displacement (s • g)))
    (hy : Graph A.operator (v t) y) :
    HasDerivAt (fun s => cis (θ s) • S.displacement (X s) (v s))
      (cis (θ t) • S.displacement (X t)
        (v' + Complex.I • (y + ((pairAmp (X t) g).im + θ') • v t))) t := by
  have hD := marked_moving_displacement_derivative S hh hX hXw hg hgw hXd hXwd hv hz hA hy
  have hPhase : HasDerivAt (fun s => cis (θ s))
      ((Complex.I * (θ' : ℂ)) * cis (θ t)) t := by
    simpa only [cis, mul_comm] using (hθ.ofReal_comp.const_mul Complex.I).cexp
  convert hPhase.smul hD using 1
  simp only [add_smul, smul_add, map_add, map_smul, ← Complex.coe_smul, smul_smul]
  rw [show Complex.I * (θ' : ℂ) * cis (θ t) = cis (θ t) * (Complex.I * (θ' : ℂ)) by ring]
  abel

end QG.Scalar.Dynamics.Radiation
