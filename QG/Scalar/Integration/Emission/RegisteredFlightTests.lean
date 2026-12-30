import QG.Scalar.Integration.Emission.RegisteredFlightDraw
import QG.Scalar.Integration.Emission.RegisteredFlightInstall

/-! Install the original whole-entrance signed menu at the matching stopped entry. -/

noncomputable section

open Set
open scoped Classical ENNReal

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.BH.IdleLaw (entry)
open QG.Scalar.Microscopic (LivePartnerLayout MixerTuple StationaryContactData)
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign OriginalMenu conjugateMixerTuple)
open QG.Scalar.Evaporation.TerminalAdmission (admissionSize)
open RawCopies (initialIndex)
open RegisteredClockBlocks (LineFlights)

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

universe u

variable {c : Constants} {x₀ x : Realized c} {w : ScalarModel.Field x} {f : Factors x} {J : ℝ}
    {barrier : Barrier} {sys : Canonical.BH.System w f J barrier}
    {P : LineFlights x₀ sys.clock.s} {t : P.Live} {k : ℕ} {d : Mesh t.val}

namespace FlightMenu

variable (U : FlightMenu.{u} P t k d)

private def menuAt {i : ℕ} (same : initialIndex d P.stopped = i) :
    OriginalMenu (fun m : Finset.range (i + 1) => dimension d m.val)
      (r t.val.1) frameHaar U.fibre U.Supplement := by
  cases same
  exact U.menu

private theorem menuAt_spec {i : ℕ} (same : initialIndex d P.stopped = i) :
    HEq (U.menuAt same) U.menu ∧
      3 ≤ (U.menuAt same).accuracy ∧
      ∀ a, (U.menuAt same).budget a ≤
        QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal (r t.val.1)) U.width (U.menuAt same).accuracy := by
  cases same
  exact ⟨HEq.rfl, U.accuracy, U.cost⟩

variable (rank : (admissionSize P.F k t.val : ℝ) ≤ Real.exp (t.val.2.1 ^ 2))
    (cap : t.val.2.1 ^ 2 + 1/16 * r t.val.1 ^ 2 ≤
      d.rate * mass t.val (initialIndex d P.stopped) ^ 2)
    (hF : P.F = barrier) (price : P.stopped = Canonical.BH.IdleLaw.stopped sys)

/-- Install the same signed menu, transporting its finite level range along the entry equality. -/
def asTests : QG.Scalar.Evaporation.TerminalSignedMenu.Tests.{u} sys k d where
  entrance := {
    orient := U.orient
    rotate := U.rotate
    action := U.action
    spin := U.spin
    enter := cast (congrArg (fun i => Iso (Dits U.orient) (Dits (dimension d i)))
      (flight_initialIndex_eq_entry d price)) (U.enter rank cap) }
  positive := U.positive
  admitted := (congrArg (fun B => U.orient ≤ admissionSize B k t.val) hF).mp U.admitted
  fibre := U.fibre
  Supplement := U.Supplement
  finiteSupplement := U.finiteSupplement
  menu := U.menuAt (flight_initialIndex_eq_entry d price)
  accuracy := (U.menuAt_spec (flight_initialIndex_eq_entry d price)).2.1
  width := U.width
  size := U.size
  cost := (U.menuAt_spec (flight_initialIndex_eq_entry d price)).2.2

theorem asTests_orient : (U.asTests rank cap hF price).entrance.orient = U.orient := rfl

theorem asTests_rotate : (U.asTests rank cap hF price).entrance.rotate = U.rotate := rfl

theorem asTests_enter :
    HEq (U.asTests rank cap hF price).entrance.enter (U.enter rank cap) := by
  change HEq (cast _ (U.enter rank cap)) (U.enter rank cap)
  exact cast_heq _ _

theorem asTests_menu : HEq (U.asTests rank cap hF price).menu U.menu :=
  (U.menuAt_spec (flight_initialIndex_eq_entry d price)).1

private theorem signedAt (G : StationaryContactData d)
    (passed :
      let mix : MixerTuple (fun m : Finset.range (initialIndex d P.stopped + 1) => dimension d m.val) :=
        fun m => ⟨G.mix m.val, G.unitary m.val⟩
      mix ∈ U.menu.signedAccepts ∧ conjugateMixerTuple mix ∈ U.menu.signedAccepts)
    {i : ℕ} (same : initialIndex d P.stopped = i) :
    let mix : MixerTuple (fun m : Finset.range (i + 1) => dimension d m.val) :=
      fun m => ⟨G.mix m.val, G.unitary m.val⟩
    mix ∈ (U.menuAt same).signedAccepts ∧ conjugateMixerTuple mix ∈ (U.menuAt same).signedAccepts := by
  cases same
  exact passed

end FlightMenu

variable {L : LivePartnerLayout sys.clock.s t.val} {D : StageDesign}
    {R : FlightReady P t L k D} {U : FlightMenu.{u} P t k (D.mesh L k)} {q δ : ℝ}

/-- Both signed tests still hold for the selected contact at the installed entry. -/
theorem FlightDraw.asTests_signed (G : FlightDraw R U q δ) (hF : P.F = barrier)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys) :
    let T := U.asTests R.rank R.cap hF price
    let mix : MixerTuple (fun m : Finset.range (entry (D.mesh L k) sys + 1) =>
        dimension (D.mesh L k) m.val) := fun m => ⟨G.contact.mix m.val, G.contact.unitary m.val⟩
    mix ∈ T.menu.signedAccepts ∧ conjugateMixerTuple mix ∈ T.menu.signedAccepts :=
  U.signedAt G.contact G.signed (flight_initialIndex_eq_entry (D.mesh L k) price)

end QG.Scalar.Integration.RegisteredEmission
