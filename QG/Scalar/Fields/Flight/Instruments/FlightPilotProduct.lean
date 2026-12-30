import QG.Scalar.Fields.Flight.Instruments.FlightPilotPaths
import QG.Scalar.Fields.Flight.Instruments.FlightPilotWord

/-! The six adaptive Fourier observations on one field, with independent
stopping times, the true mark and a common compact enclosure of all
ordinary partial products. -/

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

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {K : Set Amp}

theorem flight_pilot_product
    (h : FlightLines w S B K) (hv : ∀ f ∈ K, Amplitude f)
    (hτ : 0 < τ) {C : ℝ}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse modes (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    (D : Canonical.PilotSettings.Design) {h₀ : ℝ → ℝ} (hh : probeShape h₀)
    {N : ℕ} (hN : 1 ≤ N) {C₀ : ℝ} (hC : 1 ≤ C₀)
    {J Y : Hilbert} (Q : Split x.H J Y) {α : ℝ → Type*} (hl : ∀ l, α l → 0 < l)
    (W : PilotGrazingInstalledCosts) {K₀ : ℝ} (hK₀ : 1 ≤ K₀) :
    let P := B.prior hτ A I hI
    StationAngularTransport S P K₀ →
    ∀ (T : ∀ l, α l → PilotPlan w P N l C₀) (β : ∀ l, α l → P.box)
      (U : ∀ l j i r, Fin ((T l j).arms i r).P → ℝ → Unitary x.H x.H),
      (∀ l j i r, StationPilotPath S (T l j) (β l j) i r (U l j i r)) →
      (∀ l j, (T l j).design = D) → (∀ l j, (T l j).h₀ = h₀) →
      (∀ l j i r, FlightPilotAxes (T l j) K i r) →
      (∀ l j i r, pairedFlight S (T l j) i r) →
      (∀ l j i r, ∀ {y p u date E}, (T l j).sites i r = .grazing y p u date E → ∀ side,
        GrazingTensorHigh (E side) ((T l j).K i) W.high ∧
        GrazingTensorInfrared (E side) ((T l j).K i) W.infrared) →
      (∀ l j, AuthorizedSwitchTraces (T l j)) → (∀ l j i r, (T l j).authorized i r) →
      ∀ t : ∀ l, α l → Fin 6 → Record → ℝ,
        (∀ l j i r, t l j i r ∈ Icc ((T l j).arms i r).start ((T l j).arms i r).stop) →
      let V := fun l j i r k => U l j i r k (t l j i r)
      let F₀ := fun l j i r k => flightPilotLevel (P.z (β l j).val)
        ((T l j).arms i r) k (t l j i r)
      let word := fun (l : ℝ) (j : α l)
        (Z : ∀ i r, Fin ((T l j).arms i r).P → Unitary x.H x.H) (r : Record) (p : List (Fin 6)) =>
          (p.map (fun i => Q.left.pull (stationPilotAtoms (T l j) Z r i))).prod
      ∀ E : Set Y.E, IsCompact E →
        (∃ E' : Set Y.E, IsCompact E' ∧ ∀ l (j : α l) r (p : List (Fin 6)), p.length ≤ 6 →
          ∀ v ∈ E, word l j (V l j) r p v ∈ E') ∧
        ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ (j : α l), ∀ r ∈ (T l j).records,
          ∀ p : List (Fin 6), p.length ≤ 6 → ∀ v ∈ E,
            ‖word l j (F₀ l j) r p v - word l j (V l j) r p v‖ ≤ ε := by
  intro P hS T β U hU hD hShape hRaw hp hBank hTr he t ht V F₀ word E hE
  obtain ⟨M,hM,hAmp⟩ := flight_pilot_coefficients (w := w) hS hK₀ hC W
  have hB (l : ℝ) (j : α l) (i : Fin 6) (r : Record) : FlightPilotCoefficients (T l j) M i r :=
    hAmp (T l j) (hl l j) i r (hp l j i r) (hBank l j i r)
  have hPaths {V₀ : Set Y.E} (hV₀ : IsCompact V₀) :=
    flight_pilot_paths h hv hτ A I hI a F basis hx D hh hN hC hM Q hV₀
  refine flight_pilot_word Q T F₀ V ?_ ?_ 6 hE
  · intro V₀ hv₀
    obtain ⟨W₀,hW₀,hReach⟩ := (hPaths hv₀).1
    refine ⟨W₀,hW₀,?_⟩
    intro l j i r k v hv'
    have hOrbit := hReach (hl l j) (T l j) (β l j) i r (hD l j) (hShape l j) (hRaw l j i r)
      (hB l j i r) _ (hU l j i r) k
    exact (hOrbit _ (ht l j i r) _ (ht l j i r) v hv').2
  · intro V₀ hv₀ ε hε
    filter_upwards [(hPaths hv₀).2 ε hε] with l hAll j i r hr k v hv'
    obtain ⟨_,_,hMatch⟩ := hAll (T l j) (β l j) i r (hD l j) (hShape l j) (hRaw l j i r)
      (hB l j i r) (hTr l j) hr (he l j i r) _ (hU l j i r)
    exact (hMatch k v hv' _ (ht l j i r)).1

end QG.Scalar.Fields
