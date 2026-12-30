import QG.Scalar.Integration.Shapes.RegisteredReindexLevels
import QG.Scalar.Integration.Shapes.RegisteredFrameMeasure
import QG.Scalar.Integration.ClockLines.RegisteredLineActive
import QG.Scalar.Integration.Charts.ChartRestriction
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

/-! Reuse the elementary generators in the physical emission bank of the
smaller chart. Only original-key data enter the matching tests. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Canonical.BH.IdleLaw (Feed Live Placement entry)
open Canonical.EmissionSpace (Copies)
open RegisteredClockBlocks (LineFlights)

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {ρ : ℝ} (hs : 0 < ρ) (hr : ρ ≤ (finalCut F p o).Q.cutoff.chart.radius)
    {IZ : Iso completedHilbert completedHilbert} {C₀ : ℝ} {N : ℕ}
    (D : RawCopies (elementaryInputs c).witness IZ C₀ N)

local notation "X" => ChartRestriction.cut (finalCut F p o) hs hr

/-- Charts, shapes and all depths reside in the original Fock space. -/
def atCut : RawCopies X IZ C₀ N :=
  { D with copies := fun q => { D.copies q with } }

theorem atCut_generators (q : D.Key) (d : ℕ) :
    ((D.atCut F p o hs hr).copies q).generators d = (D.copies q).generators d := rfl

variable {J : ℝ} {H : Barrier} {w : Field (ChartRestriction.cut (finalCut F p o) hs hr)}
    {f : Factors (ChartRestriction.cut (finalCut F p o) hs hr)}
    {sys : Canonical.BH.System w f J H}
    (P : LineFlights (elementaryInputs c).witness sys.clock.s)
    (one : Function.Injective D.s) (keys : ∀ t, t ∈ range D.s ↔ P.active t)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys)
    (A : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family sys)
    (G : ∀ t : Live sys, Feed QG.Scalar.Binding.radiusCalibration (A.table.atKey t))

local notation "e" => P.installedKeys one keys price
local notation "O[" q "]" => A.table.atKey ((e) q)

/-- The initial index uses the stopped price of the chosen optical
flight and the same partner charge as the registered mesh. -/
def initialIndex {s : ScalarModel.BH.IdleLaw.Setting} (d : Mesh s)
    (stopped : ScalarModel.BH.IdleLaw.Setting → ℝ) : ℕ :=
  Driven.nearest ((s.2.1 - stopped s - d.partner - reserve s) / spacing s)

include keys price in
theorem initial_eq (q : D.Key) (mesh : HEq (D.mesh q) O[q].d)
    (h : D.initial q = initialIndex (D.mesh q) P.stopped) :
    D.initial q = O[q].initial := by
  have same : D.mesh q = O[q].d := eq_of_heq mesh
  rw [h, same, price]
  exact O[q].starting.symm

/-- The assembled column uses the copy profiles selected before the
field. The installed feed and chart need only agree at depth zero.
The whole depth sequence is transported on the original shift. -/
theorem nativeLevels
    (mesh : ∀ q, HEq (D.mesh q) O[q].d)
    (initial : ∀ q, D.initial q = initialIndex (D.mesh q) P.stopped)
    (trim : ∀ q, D.τ q = (G ((e) q)).bodies.τ)
    (width : ∀ q, D.C q = (G ((e) q)).bodies.C)
    (chart : ∀ q, HEq (D.chart q) O[q].polygonChart)
    (packed : ∀ q, HEq (D.packed q) O[q].packed)
    (shapes : ∀ q, HEq (D.shapes q) O[q].polygonShapes)
    {M : Body.Assignment f QG.Scalar.Binding.radiusCalibration} (E : Placement M A.table)
    (step : ∀ d j v, v ∈ D.slots d j → E.shifts.IZ v = IZ v)
    (enclosure : ∀ d j v, E.shifts.source.level d (j, true) v = v ↔
      v ∈ closure (Submodule.span ℂ (D.waves d j) : Set (elementaryInputs c).witness.H.E)) :
    ∃ copies : ∀ t : Live sys, Copies (x := X) QG.Scalar.Binding.radiusCalibration (A.table.atKey t).initial
        (G t).bodies.τ (G t).bodies.C (A.table.atKey t).d (A.table.atKey t).polygonShapes E.shifts.IZ,
      (∀ q d, (copies ((e) q)).generators d = (D.copies q).generators d) ∧
      ∀ d j, E.shifts.source.level d (j, true) =
        QG.Scalar.Microscopic.PhysicalAdmittedDepths.level (T := A.table) (feed := G) copies d j := by
  have same : (D.atCut F p o hs hr).ReindexData A.table G (e) := {
    setting := fun q => (P.installedKeys_setting one keys price q).symm
    measure := fun q => uniformFrames_unique (D.uniform q) O[q].frame.uniform
    image := fun _ => rfl
    initial := fun q => D.initial_eq F p o hs hr P one keys price A q (mesh q) (initial q)
    trim := trim
    price := width
    chart := chart
    mesh := mesh
    packed := packed
    shapes := shapes }
  exact (D.atCut F p o hs hr).reindexLevels G (e) same E step enclosure

end QG.Scalar.Integration.RegisteredEmission.RawCopies
