import QG.Scalar.Integration.ClockLines.RegisteredLineActive
import QG.Scalar.Integration.ClockLines.RegisteredLineFlightTransport
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPrecut
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

/-! The original opening precut on the stopped line carrier. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Witness QG.Boson QG.Approximation
open QG.Scalar.Binding.OccupiedStopped (StoppedRows)

namespace QG.Scalar.Integration.RegisteredClockBlocks.LineFlights

open private precutLinear precutLinear_apply from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

section Precut

variable {c : Constants} {x : Realized c} {s : Schedule}
    (P : LineFlights x s) (t : ScalarModel.BH.IdleLaw.Setting)

/-- The original age guard and translating window with the stopped price and old design. -/
def openingPrecut :
    Precut.Data x P.H t (QG.Scalar.Microscopic.openingAge t (s.h t.1)) (P.stopped t) (P.E.design t.2.1).list :=
  QG.Scalar.Microscopic.PhysicalPrecut.data x P.H t (P.stopped t) (P.E.design t.2.1).list
    (QG.Scalar.Microscopic.openingAge_guard t ((s.slow s.h (by simp)).2.2 t.1))

/-- The original opening precut as a bounded linear map. -/
def openingCut : Precut.Space x.H →L[ℂ] Precut.Space x.H :=
  (precutLinear (P.openingPrecut t)).mkContinuous 1 fun v => by
    rw [precutLinear_apply, one_mul]
    exact (P.openingPrecut t).apply_norm v

theorem openingCut_apply (v : Precut.Space x.H) :
    P.openingCut t v = (P.openingPrecut t).apply v :=
  precutLinear_apply _ _

theorem openingCut_contract (v : Precut.Space x.H) :
    ‖P.openingCut t v‖ ≤ ‖v‖ :=
  (P.openingPrecut t).apply_norm v

theorem openingCut_norm_le : ‖P.openingCut t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by
    rw [one_mul]
    exact P.openingCut_contract t v)

end Precut

section Installed

variable {c : Constants} {x : Realized c}
    {f : Factors x} {w : Field x} {J : ℝ} {F : Barrier}
    {sys : Canonical.BH.System w f J F}

/-- The opening cut acts as the original precut at each installed live key. -/
theorem openingCut_installed (a : Canonical.BH.Inputs sys) (rows : StoppedRows a)
    (A : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family sys) (key : Canonical.BH.IdleLaw.Live sys)
    (v : Precut.Space x.H) :
    (installed a rows).openingCut key.val v =
      (QG.Scalar.Microscopic.PhysicalPrecut.openingData (A.table.atKey key)).apply v := rfl

end Installed

section Elementary

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {ρ : ℝ} (hs : 0 < ρ) (hrChart : ρ ≤ (finalCut F p o).Q.cutoff.chart.radius)
    {J : ℝ} {H : Barrier}
    {w : Field (ChartRestriction.cut (finalCut F p o) hs hrChart)}
    (sys : Canonical.BH.System w
      (ChartRestriction.maps (finalCut F p o) hs hrChart (registeredFactors F p o)) J H)
    (a : Canonical.BH.Inputs sys) (rows : StoppedRows a)

/-- Retyping the stopped line on the elementary carrier preserves the original cut. -/
theorem openingCut_elementary (A : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family sys)
    (key : Canonical.BH.IdleLaw.Live sys) (v : Precut.Space completedHilbert) :
    (elementary F p o hs hrChart sys a rows).openingCut key.val v =
      (QG.Scalar.Microscopic.PhysicalPrecut.openingData (A.table.atKey key)).apply v := rfl

end Elementary

end QG.Scalar.Integration.RegisteredClockBlocks.LineFlights
