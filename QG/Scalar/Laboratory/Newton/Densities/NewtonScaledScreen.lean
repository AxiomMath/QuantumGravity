import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledTransport

/-! The scaled Fourier graph estimate through the installed tapers and screen. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open QG.Scalar.Records (rotorSpatialInverse)
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private phaseVectorIso from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private pack phaseRealMul phaseRealMul_norm phaseRealMul_commute pack_adjoint_phaseRealMul
  deweight_measurable deweight_bound deweightPhase deweightWave weakHilbert_eq_deweight
  deweightPhase_screen_commute from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport
open private taperedPosition_adjoint pack_adjoint_norm from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinScreenedMultiplier
open private test_wave_pack_taper deweight_phase_injective deweight_test_wave from
  QG.Scalar.Laboratory.Newton.Densities.NewtonScaledTransport

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)

/-- A position multiplier with the scaled derivative bounds acts on the
scaled phase norm through both contractive Fourier tapers and the screen. -/
theorem newton_scaled_screen {S B : ℝ} (hS : 0 < S) (hB : 0 ≤ B)
    {f θ θ' : Space3 → ℝ} (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (fderiv ℝ f))
    (hf : ∀ b, |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B * S ∧ ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * S ^ 2)
    (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, |θ' k| ≤ 1) {x y : ↥freeSpace}
    (he : weakHilbert y = hilbertFreeSpace.starProjection
      ((trialEinsteinTaperedPosition hθ' hθ'₁).adjoint
        (trialEinsteinCenterMultiply f (trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert x))))) :
    ‖newtonTestPhase S y‖ ≤ 13 * B * ‖newtonTestPhase S x‖ := by
  let U := rotorSpatialInverse V
  let p := pack (phaseRealMul hθ hθ₁ (weakHilbert x))
  let pS := pack (phaseRealMul hθ hθ₁ (newtonTestPhase S x))
  have hpRep : ⇑pS =ᵐ[volume] newtonTestWave S p := test_wave_pack_taper S x hθ hθ₁
  have hp := (Lp.memLp pS).ae_eq hpRep
  have hpEq : hp.toLp _ = pS := Lp.ext (hp.coeFn_toLp.trans hpRep.symm)
  let q := U.symm (trialEinsteinCenterMultiply f (U p))
  obtain ⟨hq, hBound⟩ := newton_scaled_multiplier hS hB h₁ h₂ hf p hp
  change MemLp (newtonTestWave S q) 2 volume at hq
  change ‖hq.toLp _‖ ≤ 13 * B * ‖hp.toLp _‖ at hBound
  rw [hpEq] at hBound
  let T := phaseRealMul hθ' hθ'₁
  let L : Wave →L[ℝ] HilbertPhase := hilbertFreeSpace.starProjection ∘L T ∘L pack.adjoint
  have hIn : trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert x) = U p := rfl
  have hOut : weakHilbert y = L q := by
    rw [he, hIn, taperedPosition_adjoint]
    rfl
  have hComm (v : Wave) : deweightPhase (L v) = L (deweightWave v) := by
    change deweightPhase (hilbertFreeSpace.starProjection (T (pack.adjoint v))) =
      hilbertFreeSpace.starProjection (T (pack.adjoint (deweightWave v)))
    rw [deweightPhase_screen_commute,
      phaseRealMul_commute deweight_measurable deweight_bound hθ' hθ'₁,
      pack_adjoint_phaseRealMul deweight_measurable deweight_bound]
  let a : ℝ := (S⁻¹)^2
  have hRep : newtonTestPhase S y = L (hq.toLp _) := by
    apply deweight_phase_injective
    calc
      _ = a • weakHilbert y + (1-a) • deweightPhase (weakHilbert y) := by
        simp only [newtonTestPhase, a, map_add, map_smul, ← weakHilbert_eq_deweight y]
      _ = a • L q + (1-a) • L (deweightWave q) := by rw [hOut, hComm]
      _ = _ := by rw [hComm, deweight_test_wave, map_add, map_smul, map_smul]
  have hInputNorm : ‖pS‖ ≤ ‖newtonTestPhase S x‖ := by
    change ‖phaseVectorIso (phaseRealMul hθ hθ₁ (newtonTestPhase S x))‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact (phaseRealMul_norm hθ hθ₁ _).trans_eq (one_mul _)
  have hOutputNorm (v : Wave) : ‖L v‖ ≤ ‖v‖ := by
    change ‖hilbertFreeSpace.starProjection (T (pack.adjoint v))‖ ≤ _
    calc
      _ ≤ ‖T (pack.adjoint v)‖ := hilbertFreeSpace.norm_starProjection_apply_le _
      _ ≤ ‖pack.adjoint v‖ := (phaseRealMul_norm hθ' hθ'₁ _).trans_eq (one_mul _)
      _ ≤ _ := pack_adjoint_norm v
  rw [hRep]
  exact (hOutputNorm _).trans (hBound.trans (mul_le_mul_of_nonneg_left hInputNorm (by positivity)))

end QG.Scalar.Laboratory
