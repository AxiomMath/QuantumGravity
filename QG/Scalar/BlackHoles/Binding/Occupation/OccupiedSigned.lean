import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAge
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourier

/-! The common age trim absorbs the signed projection before the
stopped transform, on the original and added clock coordinates. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)

namespace QG.Scalar.Binding.OccupiedFourier

open MovingOldAnalysis (lineProjection)
open OccupiedStopped

variable {c : Constants} {x : Realized c} {f : Factors x}
  {w : Field x} {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
  (I : Canonical.BH.Inputs B) (rows : StoppedRows I)

theorem lineInput_project (a : Cell) (hj : B.clock.s.floor ≤ a.dyad) (hr : 0 < r a.dyad)
    (hm : CoefficientsMeasurable I rows a.dyad hj hr a.positive)
    (v : (B.clock.H a.dyad).E) :
    lineInput I rows a.dyad hj hr a.positive hm (lineProjection B.clock a v) =
      lineInput I rows a.dyad hj hr a.positive hm v := by
  apply Lp.ext
  filter_upwards [lineInput_ae I rows a.dyad hj hr a.positive hm (lineProjection B.clock a v),
    lineInput_ae I rows a.dyad hj hr a.positive hm v,
    OccupiedAge.positive_lineProjection I a hj v] with e h₁ h₂ he
  rw [h₁, h₂]
  by_cases ht : e.2.1 ∈ Ioo (4 * r a.dyad * B.clock.s.h a.dyad) ((r a.dyad) ^ 4)
  · rw [ite_eq_left ht] at he
    simp only [OccupiedStopped.coefficients, he]
  · rw [coefficients_zero_outside_trim _ _ _ _ _ _ _ _ ht,
        coefficients_zero_outside_trim _ _ _ _ _ _ _ _ ht]

/-- The masked transform is the literal full input in
`WorkingRelease.oldFourier`, with no extra time projection. -/
theorem signedTransform_full (j : ℕ) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (hm : ∀ side, CoefficientsMeasurable I rows j hj hr side)
    (side : Bool) (v : (B.clock.H j).E) :
    signedTransform I j rows hj hr hm side v =
      I.released.fourier (r j) side (lineInput I rows j hj hr side (hm side) v) := by
  rw [signedTransform_apply]
  exact congrArg (I.released.fourier (r j) side)
    (lineInput_project I rows ⟨j, side, false, 0⟩ hj hr (hm side) v)

theorem signedTransform_project (a : Cell) (hj : B.clock.s.floor ≤ a.dyad)
    (hr : 0 < r a.dyad)
    (hm : ∀ side, CoefficientsMeasurable I rows a.dyad hj hr side)
    (v : (B.clock.H a.dyad).E) :
    signedTransform I a.dyad rows hj hr hm a.positive (lineProjection B.clock a v) =
      signedTransform I a.dyad rows hj hr hm a.positive v := by
  rw [signedTransform_full, signedTransform_full, lineInput_project]

end QG.Scalar.Binding.OccupiedFourier
