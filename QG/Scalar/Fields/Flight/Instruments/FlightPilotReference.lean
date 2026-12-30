import QG.Scalar.Fields.Flight.Instruments.FlightPilotTransfer
import QG.Scalar.Measurements.Stations.Writing.StationPilotPaths
import QG.Scalar.Measurements.Survey.Apparatus.PilotPriceEnergy

/-! Recover the ordinary cut used by each of the six returned paths. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical.StationSources Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record prefixRecord probeShape)
open QG.Scalar.Laboratory.NativePilotAdmission
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test}
  {b l C : ℝ} {P : Prior e χ b modes} {N : ℕ}

/-- Compact-label input at a fixed design and array size. Only the
undilated endpoints and the start of the constant rim axis are tested. -/
def FlightPilotAxes (T : PilotPlan w P N l C) (K : Set Amp) (i : Fin 6) (r : Record) : Prop :=
  (∀ {f y p}, T.sites i r = .rim f y p → (T.arms i r).axis (T.arms i r).start ∈ K) ∧
  ∀ {y p u date E}, T.sites i r = .grazing y p u date E → ∀ side j,
    (E side).q (T.K i) j ∈ K ∧ (E side).p (T.K i) j ∈ K

def FlightPilotCoefficients (T : PilotPlan w P N l C) (B : ℝ) (i : Fin 6) (r : Record) : Prop :=
  ∀ {y p u date E}, T.sites i r = .grazing y p u date E → ∀ side,
    ∀ s ∈ bumpDates u (date side), ‖grazingQuadratureVector ((E side).coefficients s)‖ ≤ B

theorem flight_pilot_coefficients {K : ℝ} (h : StationAngularTransport S P K)
    (hK : 1 ≤ K) (hC : 1 ≤ C) (W : PilotGrazingInstalledCosts) :
    ∃ B ≥ (0:ℝ), ∀ {N : ℕ} {l : ℝ} (T : PilotPlan w P N l C), 0 < l →
      ∀ i r, pairedFlight S T i r →
      (∀ {y p u date E}, T.sites i r = .grazing y p u date E → ∀ side,
        GrazingTensorHigh (E side) (T.K i) W.high ∧
        GrazingTensorInfrared (E side) (T.K i) W.infrared) →
        FlightPilotCoefficients T B i r := by
  obtain ⟨B,hB,hSites⟩ := h.pilotAmplitudes (w := w) hK hC (R := 0) le_rfl W
  refine ⟨B,hB,?_⟩
  intro N l T hl i r hp hE y p u date E hs side
  exact (hSites T hl i r hp).2 hs side (hE hs side).1 (hE hs side).2

/-- The comparison uses the very same return supplied with the ordinary path. -/
def FlightPilotReference (S : History → Tangent) (T : PilotPlan w P N l C)
    (β : P.box) (i : Fin 6) (r : Record) (X : ℝ → Op x.H) : Prop :=
  let A := T.arms i r
  match T.sites i r with
  | .rim _ _ _ =>
    X = fun s => stationRimField T.design w (Real.sqrt A.P) (returnedAxis S P A β.val s)
  | .grazing _ _ u date E =>
    ∃ R : Bool → ℝ → Unitary x.H x.H,
      (∀ side s j (t : ℝ) v, w.W (t • axis (E side).frame j) (R side s v) =
        R side s (x.F.D (t • pilotBandAxes (S [(P.z β.val,s)]) (E side) (T.K i) j) v)) ∧
      X = fun s => pullOp (R (decide (s ∉ bumpDates u (date false))) s)
        (A.cut s * A.generator s * A.cut s)

theorem flight_pilot_reference {T : PilotPlan w P N l C} {β : P.box} {i : Fin 6} {r : Record}
    {U : Fin (T.arms i r).P → ℝ → Unitary x.H x.H}
    (h : StationPilotPath S T β i r U) :
    ∃ X, FlightPilotReference S T β i r X ∧
      ∀ j, FlightPilotSolution (T.arms i r) j X (U j) := by
  unfold StationPilotPath at h
  unfold FlightPilotReference
  cases hs : T.sites i r with
  | rim f y p =>
    rw [hs] at h
    exact ⟨_,rfl,h⟩
  | grazing y p u date E =>
    rw [hs] at h
    obtain ⟨R,hR,hU⟩ := h
    exact ⟨_,⟨R,hR,rfl⟩,hU⟩

theorem flight_pilot_trace {T : PilotPlan w P N l C} (h : AuthorizedSwitchTraces T)
    {i : Fin 6} {r : Record} (hr : r ∈ T.records) (he : T.authorized i r) :
    let A := T.arms i r
    ∀ j, SwitchTrace (A.H j) (l*A.start) (l*A.stop) := by
  rw [T.adaptive i r]
  exact h i ⟨prefixRecord r i,Finset.mem_image.mpr ⟨r,hr,rfl⟩⟩
    ((T.authorized_prefix i r).mpr he)

theorem FlightPilotAxes.rim {T : PilotPlan w P N l C} {K : Set Amp} {i : Fin 6} {r : Record}
    (h : FlightPilotAxes T K i r) {f y p} (hs : T.sites i r = .rim f y p)
    (s : ℝ) : (T.arms i r).axis s ∈ K := by
  obtain ⟨_,_,_,_,_,hWindow⟩ := (T.limits.2.2 i r).2.2
  rw [hs] at hWindow
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hAxis,_,_,_⟩ := hWindow
  rw [(hAxis s).trans (hAxis (T.arms i r).start).symm]
  exact h.1 hs

theorem flight_pilot_side (T : PilotPlan w P N l C) (i : Fin 6) (r : Record)
    {y p u date E} (hs : T.sites i r = .grazing y p u date E)
    {s : ℝ} (h : s ∈ tsupport (T.arms i r).h) :
    s ∈ bumpDates u (date (decide (s ∉ bumpDates u (date false)))) := by
  by_cases h₀ : s ∈ bumpDates u (date false)
  · rw [decide_eq_false (fun h' => h' h₀)]
    exact h₀
  rw [decide_eq_true h₀]
  rw [(grazingWindow_data T i r hs).2.1.2.2.2.2] at h
  exact (tsupport_sub (fun t => u (t-date false)) (fun t => u (t-date true)) h).resolve_left h₀

end QG.Scalar.Fields
