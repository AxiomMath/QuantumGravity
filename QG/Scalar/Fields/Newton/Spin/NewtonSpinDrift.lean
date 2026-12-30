import QG.Scalar.Integration.Propagation.RegisteredJointWeyl
import QG.Scalar.Fields.Transfers.MovingOrderedGraph

/-! The ordinary one-spin displacement on the full joint graph core. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

/-- An ordinary drift with every label weight finite preserves the common
domain of all integer joint energy and occupation powers. -/
theorem newton_spin_drift {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {f : Amp} (hf : Amplitude f) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f))
    (L : ℝ) (v : movingEnergyCore (S.jointEnergy h 1)) :
    S.displacement (L • f) v.val ∈ movingEnergyCore (S.jointEnergy h 1) := by
  apply (Submodule.mem_iInf _).mpr
  intro m
  obtain ⟨_, _, hMove⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeyl_power S hh m
  have hWeighted : Amplitude (weightAmp (labelWeight (m + 2)) (L • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hw (m + 2)) L
  obtain ⟨_, hGraph, _⟩ := hMove (line_valid hf L) hWeighted (movingCorePower_graph _ m v)
  exact hGraph.choose

end QG.Scalar.Fields
