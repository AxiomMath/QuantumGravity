import QG.Scalar.Measurements.Stations.Writing.StationRimCost

/-! Agreement of clipped quadratures on splits with matching Weyl lines. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private stationRimOp_eq from QG.Scalar.Measurements.Stations.Writing.StationRimCost
open private physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

set_option autoImplicit false

theorem stationCopyRim {c : Constants} {x : Realized c} (w : Field x)
    {K V Y : Hilbert} (P : Split x.H K Y) (R : Split x.H V Y)
    (D : Canonical.PilotSettings.Design) {d : ℝ} (hd : 1 ≤ d)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : ∀ t : ℝ, P.left.pull (unitaryOp (x.F.D (t • f))) =
      R.left.pull (unitaryOp (x.F.D (t • g)))) :
    stationRimOp D w P d f = stationRimOp D w R d g := by
  have hW (t : ℝ) : stationWeyl (originalSectors x) P (t • f) =
      stationWeyl (originalSectors x) R (t • g) := by
    have ht := h t
    rw [physicalWeyl_eq x.F (Fields.line_valid hf t), physicalWeyl_eq x.F (Fields.line_valid hg t)] at ht
    exact ht
  apply ContinuousLinearMap.ext
  intro v
  rw [(stationRimOp_eq D w P hd hf v).2, (stationRimOp_eq D w R hd hg v).2]
  simp only [hW]

end QG.Scalar.Measurements.Stations
