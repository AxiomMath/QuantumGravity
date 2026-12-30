import QG.Scalar.Integration.Emission.RegisteredFlightCost
import QG.Scalar.Integration.Emission.RegisteredFlightTests

/-! Transport the half-net and both strict first-hit tests from
the original flight to the registered entry, using its actual mixer. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.BH.IdleLaw (entry)
open QG.Scalar.Microscopic QG.Scalar.Microscopic.StationaryFirstZeroTrace QG.Scalar.Microscopic.StationaryFirstZeroSelection
open QG.Scalar.Microscopic.PhysicalStationaryOpening (EarlyEntrance StageDesign)
open RegisteredClockBlocks (LineFlights)
open RawCopies (initialIndex)

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

universe u

variable {c : Constants} {x₀ x : Realized c} {σ : Schedule}

private def earlyPaid {s : IdleLaw.Setting} {d : Mesh s} (y : Realized c) (H : Harmonics)
    (F : Barrier) (base : StationaryContactData d) (allocation : Allocation d)
    (exterior : ExteriorFallbackMargins d) (contact : StationaryContactData d)
    (i : ℕ) (hmain : main d i) {n : ℕ} (e : Iso (Dits n) (Dits (dimension d i)))
    (net : Finset (Dits n).E) (nonempty : net.Nonempty) (cutoff : ℕ) (q : ℝ) : Prop :=
  letI := nonempty.to_subtype
  let root : UpperLevel (d := d) i :=
    ⟨i, le_rfl, Or.inl hmain, ordinary_upper base (Or.inl hmain)⟩
  let levels := Finset.range (i+1)
  let upper : ∀ m : UpperLevel (d := d) i, m.val ∈ levels :=
    fun m => Finset.mem_range.mpr (Nat.lt_succ_of_le m.property.1)
  let rows := entranceTestRows (fun u : net => e u)
  let dim := fun m : levels => dimension d m.val
  let z : MixerTuple dim := fun m => ⟨contact.mix m.val, contact.unitary m.val⟩
  let cost : Bool → MixerTuple dim → ℝ
    | false => logicalMenuError y H allocation root (F := F) base exterior levels upper rows
    | true => survivalMenuError allocation root (F := F) base exterior cutoff levels upper rows
  ∀ b, mixerTupleHaar dim {u | EarlyEntrance.outer s b / 2 < cost b u} ≤
      ENNReal.ofReal (r s.1 ^ (-q)) ∧ cost b z < EarlyEntrance.outer s b

private theorem early_of_paid {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {sys : Canonical.BH.System w f J F} {s : IdleLaw.Setting} {d : Mesh s}
    {L : LivePartnerLayout sys.clock.s s} {hp : L.price = d.partner}
    (Q : QG.Scalar.Microscopic.PhysicalStationaryOpening.ReadyContact sys d L hp)
    (T : QG.Scalar.Microscopic.PhysicalStationaryOpening.Entrance sys d)
    (contact : StationaryContactData d) (q : ℝ)
    (cutoff : ℕ) (early : cutoff + 1 ≤ entry d sys)
    (net : Finset (Dits T.orient).E) (nonempty : net.Nonempty)
    (half : ∀ v : (Dits T.orient).E, ‖v‖ = 1 → ∃ u ∈ net, ‖v - u‖ ≤ 1/2)
    (test : earlyPaid x sys.H F Q.base Q.allocation Q.exterior contact
      (entry d sys) Q.entryBand T.enter net nonempty cutoff q) :
    let levels := Finset.range (entry d sys + 1)
    let z : MixerTuple (fun m : levels => dimension d m.val) :=
      fun m => ⟨contact.mix m.val, contact.unitary m.val⟩
    ∃ A : EarlyEntrance Q T (V := Dits T.orient) LinearIsometry.id levels q,
      A.cutoff = cutoff ∧ A.net = net ∧
      ∀ b, A.cost b z < EarlyEntrance.outer s b := by
  intro levels z
  let A : EarlyEntrance Q T (V := Dits T.orient) LinearIsometry.id levels q :=
    { upper := fun m => Finset.mem_range.mpr (Nat.lt_succ_of_le m.property.1)
      cutoff := cutoff
      early := early
      net := net
      nonempty := nonempty
      half := half
      first := (test false).1
      survival := (test true).1 }
  refine ⟨A,rfl,rfl,?_⟩
  intro b
  cases b
  · exact (test false).2
  · exact (test true).2

section Compare

variable {P : LineFlights x₀ σ} {t : P.Live} {L : LivePartnerLayout σ t.val}
    {k : ℕ} {D : StageDesign} {q δ : ℝ} {R : FlightReady P t L k D}
    {U : FlightMenu.{u} P t k (D.mesh L k)}

local notation "d₀" => D.mesh L k

private theorem FlightDraw.testAt (G : FlightDraw R U q δ) (y : Realized c) (H : Harmonics)
    {F : Barrier} (hF : P.F = F) {i : ℕ} (hi : initialIndex (d₀) P.stopped = i)
    (hmain : main (d₀) i) (e : Iso (Dits U.orient) (Dits (dimension (d₀) i)))
    (he : HEq e (U.enter R.rank R.cap)) :
    earlyPaid y H F R.base R.allocation R.exterior G.contact i hmain e
      G.early.net G.early.nonempty G.early.cutoff q := by
  subst F i
  have heq := eq_of_heq he
  subst e
  unfold earlyPaid
  intro root levels upper rows dim z cost b
  let _ := G.early.nonempty.to_subtype
  have same : cost b = G.early.cost b := by
    cases b
    · exact flight_logical_eq y x₀ H P.H R.allocation R.root (F := P.F)
        R.base R.exterior R.levels R.upper R.separation (R.rows U G.early.net)
    · rfl
  rw [same]
  exact ⟨G.early.tail b, G.passed.2 b⟩

end Compare

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {sys : Canonical.BH.System w f J F} {P : LineFlights x₀ sys.clock.s}
    {t : P.Live} {L : LivePartnerLayout sys.clock.s t.val} {k : ℕ} {D : StageDesign}
    {q δ : ℝ} {R : FlightReady P t L k D} {U : FlightMenu.{u} P t k (D.mesh L k)}

/-- Install both Haar bounds and both strict events. The
terminal date is read from the same early cutoff as the flight. -/
theorem FlightDraw.installed_early (G : FlightDraw R U q δ)
    (hH : P.H = sys.H) (hF : P.F = F)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys) :
    let T := (U.asTests R.rank R.cap hF price).entrance
    let levels := Finset.range (entry (D.mesh L k) sys + 1)
    let z : MixerTuple (fun m : levels => dimension (D.mesh L k) m.val) :=
      fun m => ⟨G.contact.mix m.val, G.contact.unitary m.val⟩
    ∃ A : EarlyEntrance (R.toFlightBase.asReady hH hF price) T (V := Dits U.orient)
        LinearIsometry.id levels q,
      A.cutoff = G.early.cutoff ∧ A.net = G.early.net ∧
      ∀ b, A.cost b z < EarlyEntrance.outer t.val b := by
  intro T levels z
  let Q := R.toFlightBase.asReady hH hF price
  have h := G.testAt x sys.H hF (flight_initialIndex_eq_entry (D.mesh L k) price)
    Q.entryBand T.enter (U.asTests_enter R.rank R.cap hF price)
  exact early_of_paid Q T G.contact q G.early.cutoff
    (G.early.early.trans_eq (flight_initialIndex_eq_entry (D.mesh L k) price)) G.early.net
    G.early.nonempty G.early.half h

end QG.Scalar.Integration.RegisteredEmission
