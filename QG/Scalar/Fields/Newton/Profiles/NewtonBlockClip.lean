import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRoundedSpectrum
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Applied clipping error on the joint spectral law of a later coarse block. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open QG.Scalar.Scattering (roundedTrialCharge measurable_roundedTrialCharge)

set_option autoImplicit false

/-- The upper form bound on all projected vectors and the guarded lower
bound control the two endpoint changes on the same joint graph. -/
theorem newton_block_clip {H : Hilbert} (A : Spectral H Four) {b d δ : ℝ}
    (hδ : 0 ≤ δ) {v w : H.E}
    (hw : Graph (A.mult fun p => (p.1 : ℂ)) v w)
    (hForm : ∀ U, MeasurableSet U →
      let z := A.P U v
      let y := A.P U w
      (⟪z, y⟫_ℂ).re ≤ (d + δ) * ‖z‖ ^ 2 ∧
        (U ⊆ {p | ‖p.2‖ < b} → (b - δ) * ‖z‖ ^ 2 ≤ (⟪z, y⟫_ℂ).re)) :
    ∃ t, Graph (A.mult fun p => ((roundedTrialCharge (some b) d p).1 : ℂ)) v t ∧
      ‖t - w‖ ≤ (δ + Real.exp (-d)) * ‖v‖ := by
  classical
  have := A.finite v
  let f : Four → ℂ := fun p => (p.1 : ℂ)
  let g : Four → ℂ := fun p => ((roundedTrialCharge (some b) d p).1 : ℂ)
  let S : Set Four := {p | ‖p.2‖ < b}
  have hf : Measurable f := Complex.measurable_ofReal.comp measurable_fst
  have hg : Measurable g :=
    Complex.measurable_ofReal.comp (measurable_fst.comp (measurable_roundedTrialCharge _ _))
  have hS : MeasurableSet S := measurableSet_lt measurable_snd.norm measurable_const
  have hInt : Integrable (fun p : Four => p.1) (A.law v) := by
    have h := ((graphSpectral A hf).mp hw).1.integrable one_le_two
    simpa only [f, RCLike.re_eq_complex_re, Complex.ofReal_re] using h.re
  have hRead {U : Set Four} (hU : MeasurableSet U) :
      (⟪A.P U v, A.P U w⟫_ℂ).re = ∫ p in U, p.1 ∂A.law v := by
    rw [graphDiag A hf (projectionGraph hU hf hw), projLaw A hU]
    simp only [f, integral_complex_ofReal, Complex.ofReal_re]
  have hUpper : ∀ᵐ p ∂A.law v, p.1 ≤ d + δ := by
    refine ae_le_of_forall_setIntegral_le hInt (integrable_const _) fun U hU _ => ?_
    rw [← hRead hU, setIntegral_const, smul_eq_mul, mul_comm, A.mass v U hU]
    exact (hForm U hU).1
  have hLowerRestr : ∀ᵐ p ∂(A.law v).restrict S, b - δ ≤ p.1 := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hInt.restrict fun U hU _ => ?_
    simp_rw [Measure.restrict_restrict hU]
    have hUS := hU.inter hS
    rw [← hRead hUS, setIntegral_const, smul_eq_mul, mul_comm, A.mass v (U ∩ S) hUS]
    exact (hForm (U ∩ S) hUS).2 inter_subset_right
  have hLower := (ae_restrict_iff' hS).1 hLowerRestr
  have hErr : ∀ᵐ p ∂A.law v, ‖(g - f) p‖ ≤ (δ + Real.exp (-d)) * ‖(1 : Four → ℂ) p‖ := by
    filter_upwards [hUpper, hLower] with p hpUp hpLo
    simp only [Pi.sub_apply, f, g, Pi.one_apply, norm_one, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    change |(if d ≤ p.1 then d - Real.exp (-d)
      else if p.1 < b ∧ ‖p.2‖ < b then b else p.1) - p.1| ≤ δ + Real.exp (-d)
    have hExp := Real.exp_pos (-d)
    split_ifs with hu hl
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.2 hl.1.le)]
      have hBound := hpLo hl.2
      linarith
    · rw [sub_self, abs_zero]
      positivity
  obtain ⟨e, he, heNorm⟩ := graphOfDomination (hg.sub hf) bbOne.1 (graphOne A v)
    (add_nonneg hδ (Real.exp_pos _).le) hErr
  have hSum := graphAdd (hg.sub hf) hf he hw
  rw [sub_add_cancel] at hSum
  exact ⟨e + w, hSum, by rwa [add_sub_cancel_right]⟩

end QG.Scalar.Fields
