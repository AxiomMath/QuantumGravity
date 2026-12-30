import QG.Scalar.Fields.Newton.Cubic.NewtonShearMargin
import QG.Scalar.Integration.Experiments.RegisteredSlab

/-! Fix the common chart radius after the physical scale, before either cut. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Integration
open QG.Scalar.Geometry (weightedEntrance_exists)
open QG.Geometry (smallData_mono)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon a : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) (ha : 0 < a)

/-- Use the weighted chart entrance for the selected shell scale. Both
registrations retain the sourced evolution, tangent and signed threshold. -/
def newtonKickSlab : RegisteredSlab c r₀ cap horizon :=
  let radius := weightedEntrance_exists c (newton_shear_margin c ha).choose_spec.1
  { D with
    s := min D.s radius.choose
    positive := lt_min D.positive radius.choose_spec.1
    chart := (min_le_left _ _).trans D.chart
    entrance := fun z hz => D.entrance z (smallData_mono (min_le_left _ _) hz) }

/-- The original X₆ condition holds on the entire chosen weighted chart,
before the base point or affine direction is specified. -/
theorem newton_kick_size {z : Label} (hz : smallData (newtonKickSlab D ha).s z) :
    xNorm 6 (energyData c z) ≤ (newton_shear_margin c ha).choose := by
  have radius := weightedEntrance_exists c (newton_shear_margin c ha).choose_spec.1
  exact (radius.choose_spec.2.2 z (smallData_mono (min_le_right D.s radius.choose) hz)).2.1

end QG.Scalar.Fields
