import QG.Scalar.Integration.Calibration.CalibrationSchedule
import QG.Scalar.BlackHoles.Binding.Occupation.NativeBandwidth

/-! Include the attained physical native-band plateau in a later schedule. -/

noncomputable section
open Filter

namespace QG.Scalar.Integration
open ScalarModel ScalarModel.BH
open Canonical.BH (carrier)
open Canonical.BH.AxialInput (regularIndices)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F} {first : ℝ}

/-- Every native cut contributing at this radius accepts the tested
frequency range below the common carrier. -/
def nativeBandwidthTest (D : Canonical.BH.AxialInput.NativeBands B.Y.path first)
    (n : ℕ) (R : ℝ) : Prop :=
  (n : ℝ) + 1 ≤ carrier B R ∧
    ∀ j ∈ regularIndices B.pair R, ∀ ξ : ℝ, ξ ≤ (n : ℝ) + 1 →
      D.taper (ξ / B.clock.s.band j) = 1

theorem nativeBandwidthTest_eventually (D : Canonical.BH.AxialInput.NativeBands B.Y.path first)
    (n : ℕ) : ∀ᶠ R in atTop, nativeBandwidthTest D n R := by
  filter_upwards [(QG.Scalar.Binding.chosenCarrier_tendsto D).eventually_ge_atTop ((n : ℝ) + 1),
    QG.Scalar.Binding.carrier_native_plateau D] with R hR hPlateau
  exact ⟨hR, fun j hj ξ hξ => hPlateau j hj ξ (hξ.trans hR)⟩

theorem StageSchedule.existsNativeBandwidthRefinement {A : ScheduleInputs}
    (S : StageSchedule A) (pace : ℕ → ℕ)
    (D : Canonical.BH.AxialInput.NativeBands B.Y.path first) :
    ∃ T : StageSchedule (S.withTests pace (nativeBandwidthTest D) (nativeBandwidthTest_eventually D)),
      ∀ᶠ R in atTop, pace (T.index R) ≤ S.index R ∧
        ∀ n ≤ T.index R + 1, A.test n R ∧ A.overlap n R ∧ nativeBandwidthTest D n R :=
  S.existsCalibrationRefinement pace (nativeBandwidthTest D) (nativeBandwidthTest_eventually D)

end QG.Scalar.Integration
