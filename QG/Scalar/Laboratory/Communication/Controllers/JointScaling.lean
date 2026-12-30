import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalLaunchScaling

/-! The dilation has cost one on the ordinary joint graph. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson

set_option autoImplicit false

/-- Increasing the spatial scale decreases the free energy multiplier and
preserves the particle number. The same graph budget applies after dilation. -/
theorem jointEnergy_scaling_graphBound {H : Hilbert} (S : Sectors H) {h L : ℝ}
    (hh : 0 < h) (hL : 1 ≤ L) {m : ℕ} {v : H.E} {b : ℝ}
    (hv : (S.jointEnergy h 1).graphBound m v b) :
    (S.jointEnergy h 1).graphBound m (S.scaling L v) b := by
  obtain ⟨z, hz, hb⟩ := hv
  obtain ⟨w, hw, hNorm⟩ := QG.Scalar.Evaporation.TerminalLaunch.scaling_graph S hh hL hz
  exact ⟨w, hw, hNorm.trans hb⟩

end QG.Scalar.Measurements.Laboratory
