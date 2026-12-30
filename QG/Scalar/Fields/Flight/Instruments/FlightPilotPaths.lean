import QG.Scalar.Fields.Flight.Instruments.FlightPilotInsertions
import QG.Scalar.Fields.Flight.Instruments.FlightPilotSizes

/-! All stopped pilot comparisons at fixed array size on the original prior. -/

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

/-- Compactness of both time orders, followed by the physical estimate
for the same returned solution, at every level. -/
theorem flight_pilot_paths
    (h : FlightLines w S B K) (hv : ∀ f ∈ K, Amplitude f)
    (hτ : 0 < τ) {C : ℝ}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse modes (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    (D : Canonical.PilotSettings.Design) {h₀ : ℝ → ℝ} (hh : probeShape h₀)
    {N : ℕ} (hN : 1 ≤ N) {C₀ M : ℝ} (hC : 1 ≤ C₀) (hM : 0 ≤ M)
    {J Y : Hilbert} (Q : Split x.H J Y) {V : Set Y.E} (hV : IsCompact V) :
    let P := B.prior hτ A I hI
    (∃ E : Set Y.E, IsCompact E ∧
      ∀ {l : ℝ}, 0 < l → ∀ (T : PilotPlan w P N l C₀) (β : P.box) (i : Fin 6) (r : Record),
        T.design = D → T.h₀ = h₀ → FlightPilotAxes T K i r → FlightPilotCoefficients T M i r →
        ∀ U, StationPilotPath S T β i r U → ∀ j,
          let a := T.arms i r
          let R := fun t => stationPrefixIdleLift Q (U j t)
          ∀ t ∈ Icc a.start a.stop, ∀ s ∈ Icc a.start a.stop, ∀ v ∈ V,
            R s ((R t).symm v) ∈ E ∧ R s v ∈ E) ∧
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
      ∀ (T : PilotPlan w P N l C₀) (β : P.box) (i : Fin 6) (r : Record),
      T.design = D → T.h₀ = h₀ → FlightPilotAxes T K i r → FlightPilotCoefficients T M i r →
      AuthorizedSwitchTraces T → r ∈ T.records → T.authorized i r →
      ∀ U, StationPilotPath S T β i r U →
        ∃ X, FlightPilotReference S T β i r X ∧
          ∀ j, FlightPilotMatch (P.z β.val) (T.arms i r) j Q X (U j) V ε := by
  intro P
  let m := ⌊C₀ * (N:ℝ)^4⌋₊
  have hC' := zero_le_one.trans hC
  obtain ⟨H,hH,hSize⟩ := flight_pilot_sizes D hh hC P.future.1.le hN
  have hD := flight_pilot_operators h hv a F basis hx D m N hC' hM
  constructor
  · obtain ⟨E,hE,hReach⟩ := flight_pilot_orbit (w := w) Q hD H hV
    refine ⟨E,hE,?_⟩
    intro l hl T β i r ht hh' hK hB U hU j L R t hTime s hs v hIn
    obtain ⟨X,hX,hSol⟩ := flight_pilot_reference hU
    obtain ⟨hm,hScale⟩ := hSize T ht hh' le_rfl i r
    have hMem := flight_pilot_mem S B hv hτ A I hI Q hl T β i r ht hm hK hB X hX
    have hOrbits := hReach L j hScale X (U j) hMem (hSol j)
    refine ⟨hOrbits t hTime s hs v hIn,?_⟩
    have h₀' := hOrbits L.start (left_mem_Icc.mpr L.forward.le) s hs v hIn
    have hInit : (R L.start).symm v = v := flight_pilot_start Q (hSol j) v
    rw [hInit] at h₀'
    exact h₀'
  obtain ⟨W,hW,hLift⟩ := flight_pilot_transfer (w := w) Q hD hH hV
  obtain ⟨L,hL,hIns⟩ := flight_pilot_insertions h hv hτ A I hI a F basis hx D m N hC' hM Q hW
  intro ε hε
  obtain ⟨δ,hδ,hMatch⟩ := hLift L hL ε hε
  filter_upwards [hIns δ hδ,eventually_gt_atTop (0:ℝ)] with l hNow hl
    T β i r ht hh' hK hB hTr hr he U hU
  obtain ⟨X,hX,hSol⟩ := flight_pilot_reference hU
  obtain ⟨hm,hScale⟩ := hSize T ht hh' le_rfl i r
  have hMem := flight_pilot_mem S B hv hτ A I hI Q hl T β i r ht hm hK hB X hX
  refine ⟨X,hX,fun j => ?_⟩
  exact hMatch hl _ _ j (flight_pilot_trace hTr hr he) hScale X (U j) hMem (hSol j)
    (hNow T β i r ht hm hK hB X hX)

end QG.Scalar.Fields
