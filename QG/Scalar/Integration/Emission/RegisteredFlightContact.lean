import QG.Scalar.Integration.Emission.RegisteredFlightHaar
import QG.Scalar.Integration.Emission.RegisteredFlightStageTests
import QG.Scalar.Integration.Emission.RegisteredFlightTerminal
import QG.Scalar.Integration.Emission.RegisteredFlightSigned

/-! On a late original flight the signed draw itself gives a rounded
contact with its terminal and full finish on the installed system. -/

noncomputable section

open Filter Set
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.BH.IdleLaw (entry)
open QG.Scalar.Microscopic QG.Scalar.Microscopic.PhysicalStationaryOpening QG.Scalar.Microscopic.MainMassReference QG.Scalar.Microscopic.MainMassFlight
open RegisteredClockBlocks (LineFlights)
open RawCopies (initialIndex)

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

universe u

private def drains {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} (F : Barrier)
    (G : StationaryContactData d) (A : Allocation d) : Prop :=
  ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖)
    atTop (𝓝 0)

section AtKey

variable {c : Constants} {x₀ x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} {sys : Canonical.BH.System w f J F} {P : LineFlights x₀ sys.clock.s}
    {t : P.Live} {L : LivePartnerLayout sys.clock.s t.val} {k : ℕ} {D : StageDesign}
    {q δ : ℝ} {R : FlightReady P t L k D} {U : FlightMenu.{u} P t k (D.mesh L k)}
    (G : FlightDraw R U q δ) (hH : P.H = sys.H) (hF : P.F = F)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys)

local notation "d₀" => D.mesh L k

/-- Retain the exact entrance, allocation, chosen mixers and terminal
date for application to the ordered opening and its two axes. -/
def FlightDraw.Installed {hl : Canonical.BH.IdleLaw.activeKey sys t.val}
    (E : RoundedContact sys ⟨t.val,hl⟩ L k D) : Prop :=
  E.ready = R.toFlightBase.asReady hH hF price ∧
  E.entrance = (U.asTests R.rank R.cap hF price).entrance ∧
  E.contact = G.contact ∧
  E.terminal.cutoff = G.early.cutoff + 1

include hF price in
private theorem FlightDraw.entryTime :
    ((G.early.cutoff + 1 : ℕ) : ℝ) * period (d₀) ≤ (1 + (d₀).ε) * t.val.2.1 ^ 3 *
      (travelTime (mainMassRate (d₀) F)
        (mass t.val (entry (d₀) sys) / t.val.2.1) (d₀).x₀ +
        (d₀).x₀ ^ 2 / timedDebit k + δ) := by
  let paid (B : Barrier) (i : ℕ) :=
    ((G.early.cutoff + 1 : ℕ) : ℝ) * period (d₀) ≤ (1 + (d₀).ε) * t.val.2.1 ^ 3 *
      (travelTime (mainMassRate (d₀) B) (mass t.val i / t.val.2.1) (d₀).x₀ +
        (d₀).x₀ ^ 2 / timedDebit k + δ)
  exact (congrArg₂ paid hF (flight_initialIndex_eq_entry (d₀) price)).mp G.deadline

include hF in
private theorem FlightDraw.decayAt :
    drains F G.contact R.allocation :=
  (congrArg (fun B => drains B G.contact R.allocation) hF).mp G.decay

end AtKey

private theorem flight_passed {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {sys : Canonical.BH.System w f J F}
    {l : Canonical.BH.IdleLaw.Live sys} {L : LivePartnerLayout sys.clock.s l.val}
    {k : ℕ} {D : StageDesign}
    (E : RoundedContact sys l L k D) (T : QG.Scalar.Evaporation.TerminalSignedMenu.Tests.{u} sys k (D.mesh L k))
    (he : E.entrance = T.entrance) (G : StationaryContactData (D.mesh L k)) (hc : E.contact = G)
    (pass : let d := D.mesh L k
      let mix : MixerTuple (fun m : Finset.range (entry d sys + 1) => dimension d m.val) :=
        fun m => ⟨G.mix m.val, G.unitary m.val⟩
      mix ∈ T.menu.signedAccepts ∧ conjugateMixerTuple mix ∈ T.menu.signedAccepts) :
    T.passed E := by
  subst G
  exact ⟨he,pass⟩

/-- First work on one registered key. Its supplied contact and
cutoff suffice for both the terminal and the two complete visits. -/
private theorem eventually_finish_flight (k : ℕ) (D : StageDesign) :
    ∀ᶠ j in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
      {J : ℝ} {F : Barrier} (sys : Canonical.BH.System w f J F) (s : ScalarModel.BH.IdleLaw.Setting)
      (live : Canonical.BH.IdleLaw.activeKey sys s),
      s.1 = j → ∀ L : LivePartnerLayout sys.clock.s s,
      let d := D.mesh L k
      let i := entry d sys
      let levels := Finset.range (i + 1)
      ∀ (Q : ReadyContact sys d L rfl) (hσ : sigmaRate F ≤ 0.0036)
        (hc : s.2.1 ^ 2 + 1/16 * r s.1 ^ 2 ≤ d.rate * mass s i ^ 2)
        {available : ℕ → StageDesign → ℕ → Prop} (tests : QG.Scalar.Evaporation.TerminalSignedTable.StageTests.{u} sys available)
        (ha : available k D s.1) (T : QG.Scalar.Evaporation.TerminalSignedMenu.Tests.{u} sys k d)
        (_hT : ∀ Q, tests k D ⟨s,live⟩ ha L hc Q = T) (G : StationaryContactData d)
        (_decay : drains F G Q.allocation),
      let z : MixerTuple (fun m : levels => dimension d m.val) :=
        fun m => ⟨G.mix m.val, G.unitary m.val⟩
      z ∈ T.menu.signedAccepts ∧ conjugateMixerTuple z ∈ T.menu.signedAccepts →
      ∀ {q δ : ℝ} (cutoff : ℕ) (A : EarlyEntrance Q T.entrance (V := Dits T.entrance.orient)
        LinearIsometry.id levels q),
      A.cutoff = cutoff → (∀ b, A.cost b z < EarlyEntrance.outer s b) →
      ((cutoff + 1 : ℕ) : ℝ) * period d ≤ (1 + d.ε) * s.2.1 ^ 3 *
        (travelTime (mainMassRate d F) (mass s i / s.2.1) d.x₀ +
          d.x₀ ^ 2 / timedDebit k + δ) →
      ∃ E : RoundedContact sys ⟨s,live⟩ L k D,
        (E.ready = Q ∧ E.entrance = T.entrance ∧ E.contact = G ∧ E.terminal.cutoff = cutoff + 1) ∧
        terminalDateBudget (fun _ => D) (fun _ => δ) timedDebit k ⟨s,live⟩ L E ∧
        FlightPass tests hσ q E := by
  filter_upwards [eventually_flightTerminal k D, eventually_fullFinish_of_selected k D]
    with j terminal finish c x w f J F sys s live hl L d i levels Q hσ hc available tests ha T hT
      G decay z signed q δ cutoff A hcut event date
  subst j cutoff
  let l : Canonical.BH.IdleLaw.Live sys := ⟨s,live⟩
  let M := T.ordered (l := l) hσ hc
  obtain ⟨Z,hZ⟩ := terminal sys l rfl L Q T.entrance LinearIsometry.id levels A G event
  let E := RoundedContact.ofSelected (l := l) (k := k) (D := D) Q T.entrance G decay Z A.early hZ
  have hpass := flight_passed E T rfl G rfl signed
  let _ := M.finiteSupplement
  have accepts : E.menuMixer M.levels ∈ M.menu.accepts A.cost (EarlyEntrance.outer l.val) := by
    refine ⟨?_,?_⟩
    · exact hpass.2.1.1
    · exact event
  have full : QG.Scalar.Evaporation.TerminalSelectedEntrance.fullFinish E.inputs (r l.val.1 ^ (-(k : ℝ))) :=
    finish sys l rfl L E Q M.entrance M.enter (fun y => ⟨y,rfl⟩)
      M.levels A M.menu rfl HEq.rfl hZ accepts
  refine ⟨E,⟨rfl,rfl,rfl,hZ⟩,⟨hZ.le.trans A.early,?_⟩,full,ha,hc,?_⟩
  · change (Z.cutoff : ℝ) * period d ≤ _
    rw [hZ]
    exact date
  · rw [hT]
    exact ⟨hpass,A,hZ,accepts⟩

/-- Specialize first to one menu. The stage test can contain all the
other keys and only has to agree at this entry. -/
private theorem eventually_availableDraw (k : ℕ) (D : StageDesign) :
    ∀ᶠ j in atTop, ∀ {c : Constants} {x₀ x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    (sys : Canonical.BH.System w f J F) (P : LineFlights x₀ sys.clock.s)
    (hH : P.H = sys.H) (hF : P.F = F)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys) (hσ : sigmaRate F ≤ 0.0036)
    (t : P.Live), t.val.1 = j →
    ∀ (hl : Canonical.BH.IdleLaw.activeKey sys t.val) (L : LivePartnerLayout sys.clock.s t.val)
      (R : FlightReady P t L k D) {available : ℕ → StageDesign → ℕ → Prop}
      (tests : QG.Scalar.Evaporation.TerminalSignedTable.StageTests.{u} sys available)
      (ha : available k D t.val.1) (U : FlightMenu.{u} P t k (D.mesh L k))
      {q δ : ℝ} (G : FlightDraw R U q δ),
    (∀ Q, tests k D ⟨t.val,hl⟩ ha L (R.entryCap price) Q = U.asTests R.rank R.cap hF price) →
    ∃ E : RoundedContact sys ⟨t.val,hl⟩ L k D,
      G.Installed hH hF price E ∧
      terminalDateBudget (fun _ => D) (fun _ => δ) timedDebit k ⟨t.val,hl⟩ L E ∧
      FlightPass tests hσ q E := by
  filter_upwards [eventually_finish_flight.{u} k D] with j finish
  intro c x₀ x w f J F sys P hH hF price hσ t ht hl L R available tests ha U q δ G hT
  let Q := R.toFlightBase.asReady hH hF price
  let T := U.asTests R.rank R.cap hF price
  obtain ⟨A,hA,_,event⟩ := G.installed_early hH hF price
  exact finish sys t.val hl ht L Q hσ (R.entryCap price) tests ha T
    hT G.contact (G.decayAt hF) (G.asTests_signed hF price)
    (δ := δ) G.early.cutoff A hA event (G.entryTime hF price)

/-- A fixed-stage request, uniform over the field, allocation, complete
menu family and chosen draw. -/
def InstallsDraw (k : ℕ) (D : StageDesign) (j : ℕ) : Prop :=
  ∀ {c : Constants} {x₀ x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    (sys : Canonical.BH.System w f J F) (P : LineFlights x₀ sys.clock.s)
    (hH : P.H = sys.H) (hF : P.F = F)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys) (hσ : sigmaRate F ≤ 0.0036)
    (t : P.Live), t.val.1 = j →
    ∀ (hl : Canonical.BH.IdleLaw.activeKey sys t.val) (L : LivePartnerLayout sys.clock.s t.val)
      (R : FlightReady P t L k D)
      {available : ℕ → StageDesign → ℕ → Prop} (U : FlightMenus.{u} P available)
      (ha : available k D t.val.1) {q δ : ℝ}
      (G : FlightDraw R (U k D t ha L R.cap) q δ),
    ∃ E : RoundedContact sys ⟨t.val,hl⟩ L k D,
      G.Installed hH hF price E ∧
      terminalDateBudget (fun _ => D) (fun _ => δ) timedDebit k ⟨t.val,hl⟩ L E ∧
      FlightPass (U.asStageTests hF price hσ) hσ q E

theorem eventually_installsDraw (k : ℕ) (D : StageDesign) :
    ∀ᶠ j in atTop, InstallsDraw.{u} k D j := by
  filter_upwards [eventually_availableDraw.{u} k D] with j finish
  intro c x₀ x w f J F sys P hH hF price hσ t ht hl L R available U ha q δ G
  exact finish sys P hH hF price hσ t ht hl L R (U.asStageTests hF price hσ) ha
    (U k D t ha L R.cap) G (fun _ => rfl)

end QG.Scalar.Integration.RegisteredEmission
