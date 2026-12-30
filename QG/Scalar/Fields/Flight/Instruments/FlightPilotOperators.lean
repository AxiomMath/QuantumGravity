import QG.Scalar.Fields.Flight.Instruments.FlightPilotReference
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingCompact
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingActive
import QG.Scalar.Fields.Flight.Instruments.FlightRimCompact

/-! Uniform precompactness for the actual ordinary pilot controls. -/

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

open private grazingWindow_data grazingEndpoint_laws from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private stationReturnInverse_valid from QG.Scalar.Measurements.Stations.Readout.StationReturnFrame

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {K : Set Amp}

def flightReturnedAxes (S : History → Tangent) (B : SeedBox e hχ b τ p)
    (K : Set Amp) : Set Amp :=
  {f | ∃ (i : ↥(Metric.closedBall p B.r) × ↥(Icc (-τ) τ)) (g : Amp),
    g ∈ K ∧ f = (S [(B.z i.1.val,i.2.val)]).inverse g}

theorem flight_returned_valid (S : History → Tangent) (B : SeedBox e hχ b τ p)
    (hv : ∀ f ∈ K, Amplitude f) : ∀ f ∈ flightReturnedAxes S B K, Amplitude f := by
  rintro _ ⟨i,g,hg,rfl⟩
  exact stationReturnInverse_valid _ (hv g hg)

def flightPilotOperators (w : Field x) (D : Canonical.PilotSettings.Design)
    (m N : ℕ) (C₀ M : ℝ) (K : Set Amp) : Set (Op x.H) :=
  flightRimOperators w D m K ∪
    ⋃ j : Fin (m+1), ⋃ n : Fin (⌊C₀ * (N:ℝ)^(3/4:ℝ)⌋₊ + 1),
      flightGrazingOperators w n.val (C₀ * j.val) M K

theorem flight_pilot_operators (h : FlightLines w S B K) (hv : ∀ f ∈ K, Amplitude f)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    (D : Canonical.PilotSettings.Design) (m N : ℕ)
    {C₀ M : ℝ} (hC : 0 ≤ C₀) (hM : 0 ≤ M) :
    FlightCompactOperators (flightPilotOperators w D m N C₀ M (flightReturnedAxes S B K)) := by
  have hK : IsCompact (ampLp '' flightReturnedAxes S B K) := h.1
  have hValid := flight_returned_valid S B hv
  refine (flight_rim_compact w D m hK hValid).union (FlightCompactOperators.iUnion ?_)
  intro j
  refine FlightCompactOperators.iUnion (fun n => ?_)
  exact flight_grazing_compact w a F basis hx n.val (mul_nonneg hC (Nat.cast_nonneg _))
    hM hK hValid

theorem flight_pilot_mem (S : History → Tangent) (B : SeedBox e hχ b τ p)
    (hv : ∀ f ∈ K, Amplitude f)
    (hτ : 0 < τ) {C : ℝ}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse modes (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    {J Y : Hilbert} (Q : Split x.H J Y)
    {D : Canonical.PilotSettings.Design} {m N : ℕ} {l C₀ M : ℝ} (hl : 0 < l) :
    let P := B.prior hτ A I hI
    ∀ (T : PilotPlan w P N l C₀) (β : P.box) (i : Fin 6) (r : Record),
      T.design = D → (T.arms i r).P ≤ m → FlightPilotAxes T K i r →
      FlightPilotCoefficients T M i r →
      ∀ X, FlightPilotReference S T β i r X → ∀ s ∈ tsupport (T.arms i r).h,
        X s ∈ flightPilotOperators w D m N C₀ M (flightReturnedAxes S B K) := by
  intro P T β i r hD hm hAxes hCoeff X hX s hs
  let U := S [(P.z β.val,s)]
  let a := T.arms i r
  have hTime := a.valid.2.1 hs
  have hDate := T.limits.2.2 i r
  have hStop : s ≤ τ/2 := (hTime.2.trans hDate.2.1).trans T.limits.2.1.le
  have hTime' : s ∈ Icc (-τ) τ :=
    ⟨(neg_nonpos.mpr hτ.le).trans ((T.limits.1.trans hDate.1).trans hTime.1),
      hStop.trans (half_le_self hτ.le)⟩
  have hMem (f : Amp) (hf : f ∈ K) : U.inverse f ∈ flightReturnedAxes S B K :=
    ⟨(β,⟨s,hTime'⟩),f,hf,rfl⟩
  unfold FlightPilotReference at hX
  cases hSite : T.sites i r with
  | rim f y p =>
    rw [hSite] at hX
    refine Or.inl ⟨a.P,a.levels_positive,hm,returnedAxis S P a β.val s,
      hMem _ (hAxes.rim hSite s),?_⟩
    rw [hX, hD]
  | grazing y p u date E =>
    rw [hSite] at hX
    obtain ⟨R,hR,rfl⟩ := hX
    let side := decide (s ∉ bumpDates u (date false))
    have ht : s ∈ bumpDates u (date side) := flight_pilot_side T i r hSite hs
    let F := E side
    let g := pilotBandAxes U F (T.K i)
    let count := ⌊C₀ * (N:ℝ)^(3/4:ℝ)⌋₊
    have hCount : F.n ≤ count := Nat.le_floor ((grazingWindow_data T i r hSite).1 side).2.2.2.1
    have hK := hAxes.2 hSite side
    have hShift := flight_grazing_shift T hl i r hSite side U
      (fun j => hv _ (hK j).1) (fun j => hv _ (hK j).2)
    have hAll (j : AxisIndex (Fin F.n)) : g j ∈ flightReturnedAxes S B K := by
      rcases j with ⟨j,b⟩
      cases b
      · exact hMem _ (hK j).1
      · exact hMem _ (hK j).2
    refine Or.inr (mem_iUnion.mpr ⟨⟨a.P,Nat.lt_succ_of_le hm⟩,mem_iUnion.mpr
      ⟨⟨F.n,Nat.lt_succ_of_le hCount⟩,?_⟩⟩)
    refine ⟨F.frame,F.cut,g,R side s,F.coefficients s,hShift,hAll,hR side s,
      (grazingEndpoint_laws T i r hSite side).1,hCoeff hSite side s ht,?_⟩
    exact congrArg (pullOp (R side s))
      ((flight_grazing_on T i r hSite side Q U (R side s) (hR side s)).1 s ht)

end QG.Scalar.Fields
