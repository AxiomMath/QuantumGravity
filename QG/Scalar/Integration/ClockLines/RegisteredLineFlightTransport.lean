import QG.Scalar.Integration.Charts.ChartRestriction
import QG.Scalar.Integration.ClockLines.RegisteredLineFlights

/-! The installed optical flight data on the original Fock carrier. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {ρ : ℝ} (hs : 0 < ρ) (hrChart : ρ ≤ (finalCut F p o).Q.cutoff.chart.radius)

section Transport

variable {s : Schedule}
    (P : LineFlights (ChartRestriction.cut (finalCut F p o) hs hrChart) s)

/-- Retype the restricted flight data on the elementary witness. -/
def LineFlights.toElementary : LineFlights (elementaryInputs c).witness s where
  F := P.F
  E := P.E
  travel := P.travel
  H := P.H
  wave := P.wave
  optics := P.optics
  e := P.e
  input X := { P.input X with }
  incident := { P.incident with }
  pulse := P.pulse
  recoil R hR l hl z := { P.recoil R hR l hl z with }
  row R hR l hl z :=
    let A := P.row R hR l hl z
    { A with
      band := { A.band with }
      flight := { A.flight with } }
  flight j hj q X hl :=
    let G := P.flight j hj q X hl
    { G with number := { G.number with } }

theorem LineFlights.toElementary_raw (j : ℕ) :
    (P.toElementary F p o hs hrChart).raw j = P.raw j := rfl

theorem LineFlights.toElementary_free (j : ℕ) :
    (P.toElementary F p o hs hrChart).free j = P.free j := rfl

theorem LineFlights.toElementary_before (j : ℕ) :
    (P.toElementary F p o hs hrChart).before j = P.before j := rfl

end Transport

variable {J : ℝ} {H : Barrier}
    {w : Field (ChartRestriction.cut (finalCut F p o) hs hrChart)}
    (sys : Canonical.BH.System w
      (ChartRestriction.maps (finalCut F p o) hs hrChart (registeredFactors F p o)) J H)
    (a : Canonical.BH.Inputs sys) (rows : QG.Scalar.Binding.OccupiedStopped.StoppedRows a)

/-- The canonical installed stopped rows viewed on the elementary witness. -/
def LineFlights.elementary : LineFlights (elementaryInputs c).witness sys.clock.s :=
  (LineFlights.installed a rows).toElementary F p o hs hrChart

/-- The guarded stopped operator is the actual installed row on every release label. -/
theorem LineFlights.elementary_raw (j : ℕ) (h : 0 < r j) :
    (LineFlights.elementary F p o hs hrChart sys a rows).raw j =
      QG.Scalar.Binding.OccupiedMeasurable.raw a rows j h := by
  rw [LineFlights.elementary, LineFlights.toElementary_raw]
  exact funext (LineFlights.raw_eq a rows j h)

end QG.Scalar.Integration.RegisteredClockBlocks
