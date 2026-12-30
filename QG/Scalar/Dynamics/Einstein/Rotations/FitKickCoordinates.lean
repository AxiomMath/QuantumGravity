import QG.Scalar.Geometry.Dirichlet.Buffers
import QG.Scalar.Geometry.Dirichlet.Descent
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleSteps

/-! Ordinary coordinates at the start of a fitted cut. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry (energyData_smul x_smul coordinates_add coordinates_smul)

set_option autoImplicit false

/-- At zero reference strength the current kick contributes its coordinates multiplied by `t`. -/
theorem response_fit_kick_coordinates (c : Constants) {d : History} {i : ℕ} (hi : i < d.length)
    (Y : ℕ → History → ℝ → Amp) (n : ℕ) (t : ℝ) (hY : X 0 (Y n (d.take i) t)) :
    coordinates 0 (scaleCutStart c d i Y (fun _ => 0) n t) =
      coordinates 0 (Y n (d.take i) t) + t • coordinates 0 (energyData c d[i].1) := by
  have hLabel : X 0 (energyData c d[i].1) := Canonical.CarrierLabels.smoothLabels c d[i].1 0
  simp only [scaleCutStart, zero_add, scaled, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some, energyData_smul]
  rw [coordinates_add hY (x_smul t hLabel), coordinates_smul t hLabel]

end QG.Scalar.Fields
