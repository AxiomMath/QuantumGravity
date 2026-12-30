import QG.Scalar.Integration.Emission.RegisteredFlightTests
import QG.Scalar.Integration.ClockLines.RegisteredLineActive
import QG.Scalar.Integration.Shapes.RegisteredShapeFamily
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSignedTable

/-! Install the original family of whole-entrance tests at the matching live setting. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.BH.IdleLaw (Live entry)
open QG.Scalar.Microscopic (LivePartnerLayout)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (ReadyContact StageDesign)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)
open RawCopies (initialIndex)
open RegisteredClockBlocks (LineFlights)

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

universe u

variable {c : Constants} {x₀ : Realized c}

/-- The supplied tests for each available original flight and layout, at its stopped entry. -/
abbrev FlightMenus {σ : Schedule} (P : LineFlights x₀ σ)
    (available : ℕ → StageDesign → ℕ → Prop) :=
  ∀ (k : ℕ) (D : StageDesign) (t : P.Live), available k D t.val.1 →
    ∀ (L : LivePartnerLayout σ t.val),
      let d := D.mesh L k
      t.val.2.1 ^ 2 + 1/16 * r t.val.1 ^ 2 ≤ d.rate * mass t.val (initialIndex d P.stopped) ^ 2 →
      FlightMenu.{u} P t k d

variable {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {barrier : Barrier}
    {sys : Canonical.BH.System w f J barrier}

/-- Both directions retain the complete setting and transport only its activity proof. -/
def flightKeys (P : LineFlights x₀ sys.clock.s)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys) : P.Live ≃ Live sys where
  toFun t := ⟨t.val, Eq.mp (congrFun (P.active_eq rfl price) t.val) t.property⟩
  invFun l := ⟨l.val, Eq.mpr (congrFun (P.active_eq rfl price) l.val) l.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {P : LineFlights x₀ sys.clock.s}

theorem flightKeys_val (price : P.stopped = Canonical.BH.IdleLaw.stopped sys) (t : P.Live) :
    (flightKeys P price t).val = t.val := rfl

theorem flightKeys_symm_val (price : P.stopped = Canonical.BH.IdleLaw.stopped sys) (l : Live sys) :
    ((flightKeys P price).symm l).val = l.val := rfl

/-- The original capacity holds at the installed entry of the same mesh. -/
theorem FlightReady.entryCap {t : P.Live} {k : ℕ} {D : StageDesign}
    {L : LivePartnerLayout sys.clock.s t.val} (R : FlightReady P t L k D)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys) :
    t.val.2.1 ^ 2 + 1/16 * r t.val.1 ^ 2 ≤
      (D.mesh L k).rate * mass t.val (entry (D.mesh L k) sys) ^ 2 := by
  rw [← flight_initialIndex_eq_entry (D.mesh L k) price]
  exact R.cap

variable {available : ℕ → StageDesign → ℕ → Prop} (U : FlightMenus.{u} P available)
    (hF : P.F = barrier) (price : P.stopped = Canonical.BH.IdleLaw.stopped sys)
    (hσ : sigmaRate barrier ≤ 0.0036)

/-- Read the supplied menu at the matching flight and install it with the original rank and capacity. -/
def FlightMenus.asStageTests : StageTests.{u} sys available :=
  fun k D l ha L hc _ =>
    let t := (flightKeys P price).symm l
    let d := D.mesh L k
    have cap : t.val.2.1 ^ 2 + 1/16 * r t.val.1 ^ 2 ≤ d.rate * mass t.val (initialIndex d P.stopped) ^ 2 := by
      rw [flight_initialIndex_eq_entry d price]
      exact hc
    have hσ₀ : sigmaRate P.F ≤ 0.0036 :=
      (congrArg (fun F => sigmaRate F ≤ 0.0036) hF).mpr hσ
    let rank := flight_admission_bound sys.pair hσ₀ t k
    (U k D t ha L cap).asTests rank cap hF price

/-- Specialization gives exactly the supplied menu, for every ready witness on the installed mesh. -/
theorem FlightMenus.asStageTests_at {t : P.Live} {k : ℕ} {D : StageDesign}
    {L : LivePartnerLayout sys.clock.s t.val} (R : FlightReady P t L k D)
    (ha : available k D t.val.1) (ready : ReadyContact sys (D.mesh L k) L rfl) :
    U.asStageTests hF price hσ k D (flightKeys P price t) ha L (R.entryCap price) ready =
      (U k D t ha L R.cap).asTests R.rank R.cap hF price := rfl

end QG.Scalar.Integration.RegisteredEmission
