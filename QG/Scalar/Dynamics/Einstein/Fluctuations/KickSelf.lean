import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Dynamics.Einstein.Fluctuations.RegularChange
import QG.Scalar.Dynamics.Einstein.Fluctuations.ShearRay

/-! The kick tangent in the direction of the incident amplitude. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private normAmp_ae_eq normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- On the incident amplitude the correction from the kick tangent is
twice the change in the centre, also in the amplitude norm. -/
theorem kick_centre_self {c : Constants} (A : Shear c) {l : ℝ} (hl : 0 < l)
    {f : Amp} (hf : Amplitude f) :
    let C := responseLargeKickCenterLabel A hl
    (kickTangent A hl f).direct f - f =ᵐ[volume] (2 : ℝ) • (C f - f) ∧
      normAmp ((kickTangent A hl f).direct f - f) = 2 * normAmp (C f - f) := by
  intro C
  let p := (kickTangent A hl f).direct f
  have hT : p = (responseLargeKickQuadratic A hl f).quadraticShearLabel (-1 / c.hbar) f :=
    (kickTangent_apply A hl f hf).1
  have hZeroInput : dilate l (l • (0 : Amp)) = 0 := by
    rw [smul_zero]
    funext k i
    simp [dilate]
  have hZeroDrift : (A.form (shift (0 : Amp))).drift (-1 / c.hbar) = 0 := by
    simpa using A.wick_drift_smul (zero_amplitude : Amplitude (0 : Amp)) 0 (-1 / c.hbar)
  have hZero : C 0 =ᵐ[volume] 0 := by
    unfold C responseLargeKickCenterLabel
    rw [hZeroInput, hZeroDrift, map_zero, zero_add]
    simpa only [smul_zero] using config_zero.const_smul (l⁻¹ : ℂ)
  have hRay : C 0 =ᵐ[volume] C f - p + (C f - f) := by
    simpa only [← hT, neg_one_smul, add_neg_cancel, neg_sq, one_pow, one_smul, sub_eq_add_neg]
      using large_kick_centre_ray A hl hf hf (-1)
  have hSelf : p - f =ᵐ[volume] (2 : ℝ) • (C f - f) := by
    filter_upwards [hZero.symm.trans hRay] with k hk
    change 0 = C f k - p k + (C f k - f k) at hk
    change p k - f k = (2 : ℝ) • (C f k - f k)
    rw [two_smul, ← sub_eq_zero]
    calc
      _ = -(C f k - p k + (C f k - f k)) := by abel
      _ = 0 := by rw [← hk, neg_zero]
  have hChange : Amplitude (C f - f) :=
    amplitude_sub (amplitude_add hf (amplitude_smul _ (config_valid _))) hf
  refine ⟨hSelf, ?_⟩
  rw [normAmp_ae_eq hSelf, normAmp_real_smul _ hChange,
    abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]

end QG.Scalar.Dynamics.Einstein
