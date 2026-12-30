import QG.Scalar.Laboratory.Newton.Densities.NewtonPositionGain
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledScreen
import QG.Scalar.Laboratory.Newton.Densities.NewtonTestPair
import QG.Scalar.Laboratory.Newton.Densities.NewtonTestRescale

/-! A position multiplier with the physical width, followed by the
output taper and the screen. A test supported on |k| < u gains u/S
in the weak norm while retaining a uniform scaled order-two bound. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- Joint weak and scaled bounds on one physical direction at scale S. -/
def NewtonTestBound (u S A : ℝ) (x : E) : Prop :=
  weakNorm x ≤ u / S * A ∧ ‖newtonTestPhase S x‖ ≤ A

theorem NewtonTestBound.mono {u S A B : ℝ} {x : E} (h : NewtonTestBound u S A x)
    (hu : 0 < u) (hS : u ≤ S) (hAB : A ≤ B) : NewtonTestBound u S B x :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_left hAB (div_nonneg hu.le (hu.le.trans hS))), h.2.trans hAB⟩

theorem NewtonTestBound.dilate {u S A : ℝ} {x : E} (h : NewtonTestBound u S A x)
    (hu : 0 < u) (hUS : u ≤ S) (hS : S ≤ 1) :
    ∃ (s : ℝ) (hs : 0 < s), ‖newtonPhaseDilation hs x‖ ≤ 3 * Real.sqrt u * A :=
  newton_test_rescale x hu hUS hS ((norm_nonneg _).trans h.2) h.1 h.2

theorem NewtonTestBound.pair {u S A : ℝ} {x : E} (h : NewtonTestBound u S A x)
    (hu : 0 < u) (hUS : u ≤ S) (hS : S ≤ 1) {y : Amp} (hy : X 2 y)
    (hyW : Amplitude (weightAmp newtonInverseFrequency y)) :
    |trialWeakPhasePair (newtonPoint y) x| ≤
      4 * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * A :=
  newton_test_pair x hu hUS hS ((norm_nonneg _).trans h.2) h.1 h.2 hy hyW

/-- The bound after a first position multiplication, for any pair
of tapers, uniform over centers, widths and frequency cutoffs. -/
theorem newton_screen_low : ∃ C > (0:ℝ), ∀ {u ℓ B : ℝ}, 0 < u → 1 ≤ ℓ → 0 ≤ B →
    ∀ {f θ θ' : Space3 → ℝ}, Differentiable ℝ f → Differentiable ℝ (fderiv ℝ f) →
    (∀ b, |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B * ℓ⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * (ℓ⁻¹)^2) →
    ∀ hf : MemLp f 2 volume, ‖hf.toLp f‖ ≤ B * (ℓ * Real.sqrt ℓ) →
    ∀ (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
      (hθ' : Measurable θ') (hθ'₁ : ∀ k, |θ' k| ≤ 1) {v : Amp},
      X 2 v → (∀ k : Space3, u ≤ ‖k‖ → v k = 0) →
      ∀ {y : E}, weakHilbert y = hilbertFreeSpace.starProjection
        ((trialEinsteinTaperedPosition hθ' hθ'₁).adjoint
          (trialEinsteinCenterMultiply f
            (trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert (newtonPoint v))))) →
        NewtonTestBound u (max u ℓ⁻¹) (C * B * normAmp v) y := by
  obtain ⟨K,hK,price⟩ := newton_position_gain
  let C := max K 26
  refine ⟨C,hK.trans_le (le_max_left _ _),?_⟩
  intro u ℓ B hu hℓ hB f θ θ' h₁ h₂ hf hMem hVol hθ hθ₁ hθ' hθ'₁ v hv hs y he
  let S := max u ℓ⁻¹
  have hUS : u ≤ S := le_max_left _ _
  have hS : 0 < S := hu.trans_le hUS
  have hLS : ℓ⁻¹ ≤ S := le_max_right _ _
  have hN : 0 ≤ normAmp v := Real.sqrt_nonneg _
  constructor
  · let T := trialEinsteinTaperedPosition hθ' hθ'₁
    have hT : ‖T.adjoint‖ ≤ 1 :=
      (ContinuousLinearMap.adjoint.norm_map T).trans_le (trialEinsteinTaperedPosition_norm hθ' hθ'₁)
    have hGain := price hu hℓ hB f h₁.continuous.measurable (fun b => (hf b).1) hMem hVol
      hθ hθ₁ hv hs
    unfold weakNorm
    rw [he]
    refine (hilbertFreeSpace.norm_starProjection_apply_le _).trans ((T.adjoint.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hT).trans (hGain.trans ?_)))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hB) hN)
      (div_nonneg hu.le hS.le)
  · have hL := inv_nonneg.mpr (zero_le_one.trans hℓ)
    have hF (b) : |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B * S ∧
        ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * S^2 :=
      ⟨(hf b).1,(hf b).2.1.trans (mul_le_mul_of_nonneg_left hLS hB),
        (hf b).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLS _) hB)⟩
    calc
      _ ≤ 13 * B * ‖newtonTestPhase S (newtonPoint v)‖ :=
        newton_scaled_screen hS hB h₁ h₂ hF hθ hθ₁ hθ' hθ'₁ he
      _ ≤ 13 * B * (2 * normAmp v) :=
        mul_le_mul_of_nonneg_left (newton_test_phase_low hu hUS hv hs) (by positivity)
      _ = 26 * B * normAmp v := by ring
      _ ≤ C * B * normAmp v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) hN

end QG.Scalar.Laboratory
