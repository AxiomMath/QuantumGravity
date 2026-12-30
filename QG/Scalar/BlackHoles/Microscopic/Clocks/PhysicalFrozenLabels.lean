import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenChart
import QG.Canonical.BlackHoles.IncidentCalibration

/-! Fix the same old label chart at every active radius of the dyad. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.BH.OldSource

namespace QG.Scalar.Microscopic.PhysicalFrozenChart

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {s : IdleLaw.Setting} {hr : 0 < r s.1}
  {n m : ℕ} {frames : QG.Canonical.BH.IdleLaw.Frames s n m} {S : Sections x frames}
  (L : Labelled a (r s.1) hr S)

private def transportLabels {μ ν : Measure Front.Fine} (h : μ = ν)
    (A : x.H.E →ₗᵢ[ℂ] Lp x.H.E 2 ν) : x.H.E →ₗᵢ[ℂ] Lp x.H.E 2 μ :=
  h.symm ▸ A

private theorem transportLabels_apply {μ ν : Measure Front.Fine} (h : μ = ν)
    (A : x.H.E →ₗᵢ[ℂ] Lp x.H.E 2 ν) (v : x.H.E) (q : Front.Fine) :
    transportLabels h A v q = A v q := by
  subst μ
  rfl

/-- Transport the fixed old labels using the original equality of the
release measures, keeping the same complementary split. -/
def labelsAt (H : IncidentCalibration.OnInputs a) (R : ℝ) (hR : 0 < R) :
    Labelled a R hR S where
  split := L.split
  labels := transportLabels (H.commonMeasure R s.1) L.labels

theorem labelsAt_apply (H : IncidentCalibration.OnInputs a) (R : ℝ) (hR : 0 < R)
    (v : x.H.E) (q : Front.Fine) : (labelsAt L H R hR).labels v q = L.labels v q :=
  transportLabels_apply (H.commonMeasure R s.1) L.labels v q

/-- The residual optical action in a fixed labelled split extends
unchanged to all radii of the released placement. -/
theorem right_at (hRight : ∀ U : Op x.H, L.split.right.pull U =
    (a.released.placement (r s.1)).residual.right.pull U) (R : ℝ) (U : Op x.H) :
    L.split.right.pull U = (a.released.placement R).residual.right.pull U := by
  rw [hRight, a.released.residualCoordinates, a.released.residualCoordinates]

variable (G : Split x.H x.H x.H)
variable [IsSeparable (a.released.placement (r s.1)).labelMeasure]

/-- The same-label clause at every later radius follows from the
fixed chart and the original common-measure identity. -/
theorem read_labelsAt (H : IncidentCalibration.OnInputs a) (R : ℝ) (hR : 0 < R)
    (v z : x.H.E) :
    read L G (G.pair v z) =ᵐ[(a.released.placement (r s.1)).labelMeasure]
      fun q => (labelsAt L H R hR).split.pair ((labelsAt L H R hR).labels v q) z := by
  filter_upwards [read_onPair L G v z] with q hq
  rw [hq, labelsAt_apply]
  rfl

end QG.Scalar.Microscopic.PhysicalFrozenChart
