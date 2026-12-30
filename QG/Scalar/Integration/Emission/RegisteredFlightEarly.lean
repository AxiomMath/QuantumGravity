import QG.Scalar.Integration.Emission.RegisteredFlightAdmission
import QG.Scalar.Integration.Emission.RegisteredFlightBase
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryDyadMenu

/-! The two early tests of an original stopped flight. The rows
include the entire admitted half-net and every microscopic direction. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic QG.Scalar.Microscopic.StationaryFirstZeroTrace QG.Scalar.Microscopic.StationaryFirstZeroSelection
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign EarlyEntrance roundedCutoffExponent)
open QG.Scalar.Evaporation.TerminalAdmission (admissionSize)
open RegisteredClockBlocks (LineFlights)
open RawCopies (initialIndex)

set_option autoImplicit false
set_option maxHeartbeats 650000

universe u

variable {c : Constants} {x : Realized c} {σ : Schedule}

/-- Data fixed on the actual live key before reading the ordered
tests. The cutoff estimate uses the selected stage's exponent. -/
structure FlightReady (P : LineFlights x σ) (t : P.Live) (L : LivePartnerLayout σ t.val)
    (k : ℕ) (D : StageDesign) extends FlightBase P t L k D where
  rank : (admissionSize P.F k t.val : ℝ) ≤ Real.exp (t.val.2.1 ^ 2)
  cap : t.val.2.1 ^ 2 + 1/16 * r t.val.1 ^ 2 ≤
    (D.mesh L k).rate * mass t.val (initialIndex (D.mesh L k) P.stopped) ^ 2
  growth : ((initialIndex (D.mesh L k) P.stopped + 1 : ℕ) : ℝ) ≤
    r t.val.1 ^ (2 + roundedCutoffExponent k)

variable {P : LineFlights x σ} {t : P.Live} {L : LivePartnerLayout σ t.val}
    {k : ℕ} {D : StageDesign} (R : FlightReady P t L k D)
    (U : FlightMenu.{u} P t k (D.mesh L k))

local notation "d₀" => D.mesh L k
local notation "m₀" => initialIndex (d₀) P.stopped

namespace FlightReady

def root : UpperLevel (d := d₀) m₀ :=
  ⟨_, le_rfl, Or.inl R.entryBand, ordinary_upper R.base (Or.inl R.entryBand)⟩

abbrev levels (_ : FlightReady P t L k D) := Finset.range (m₀ + 1)

theorem upper (m : UpperLevel (d := d₀) m₀) : m.val ∈ R.levels :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le m.property.1)

abbrev rows (net : Finset (Dits U.orient).E) :=
  entranceTestRows (fun i : net => U.enter R.rank R.cap i)

end FlightReady

local notation "dims" => fun m : R.levels => dimension (d₀) (Subtype.val m)

/-- The bad events are priced before choosing a contact, with one
net for both tests and the same finite levels as the signed event. -/
structure FlightEarly (q : ℝ) where
  cutoff : ℕ
  early : cutoff + 1 ≤ m₀
  net : Finset (Dits U.orient).E
  nonempty : net.Nonempty
  half : ∀ v : (Dits U.orient).E, ‖v‖ = 1 → ∃ u ∈ net, ‖v - u‖ ≤ 1/2
  first : letI := nonempty.to_subtype
    mixerTupleHaar (dims)
      {z | EarlyEntrance.outer t.val false / 2 <
        logicalMenuError x P.H R.allocation R.root (F := P.F) R.base R.exterior R.levels
          R.upper (R.rows U net) z} ≤ ENNReal.ofReal (r t.val.1 ^ (-q))
  survival : letI := nonempty.to_subtype
    mixerTupleHaar (dims)
      {z | EarlyEntrance.outer t.val true / 2 <
        survivalMenuError R.allocation R.root (F := P.F) R.base R.exterior cutoff R.levels
          R.upper (R.rows U net) z} ≤ ENNReal.ofReal (r t.val.1 ^ (-q))

namespace FlightEarly

variable {R U} {q : ℝ} (A : FlightEarly R U q)

def cost (b : Bool) : MixerTuple (dims) → ℝ :=
  letI := A.nonempty.to_subtype
  match b with
  | false => logicalMenuError x P.H R.allocation R.root (F := P.F) R.base R.exterior R.levels
      R.upper (R.rows U A.net)
  | true => survivalMenuError R.allocation R.root (F := P.F) R.base R.exterior A.cutoff R.levels
      R.upper (R.rows U A.net)

theorem continuous_cost (b : Bool) : Continuous (A.cost b) := by
  let _ := A.nonempty.to_subtype
  cases b
  · exact logicalMenuError_continuous x P.H R.allocation _ R.base R.exterior
      R.levels R.upper R.separation _
  · exact survivalMenuError_continuous R.allocation _ R.base R.exterior A.cutoff _ _ _

theorem tail (b : Bool) :
    mixerTupleHaar (dims) {z | EarlyEntrance.outer t.val b / 2 < A.cost b z} ≤
      ENNReal.ofReal (r t.val.1 ^ (-q)) := by
  cases b
  · exact A.first
  · exact A.survival

end FlightEarly

end QG.Scalar.Integration.RegisteredEmission
