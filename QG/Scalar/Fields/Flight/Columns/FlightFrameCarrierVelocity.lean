import QG.Scalar.Fields.Flight.Corrections.FlightFrameConeGerm
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowBounds
import QG.Scalar.Fields.Flight.Screen.FlightFrameSpatialVelocity
import QG.Scalar.Fields.Flight.Columns.FlightFrameSeedRestore

import QG.Scalar.Geometry.Flow.CutLimit

/-! Both signs and both orders of the physical velocity follow from
the spatial residual of a single restored column. The moment order
and the residual constant can be chosen after the symbol bounds. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Geometry.Hamiltonian
open ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Laboratory.PilotGrazingAmbient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

local notation "Time" => Param × ℝ
local notation "Phase" => Space3 × Space3

attribute [local instance] flightFrameTopology

local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ

theorem flight_frame_carrier_velocity (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.flow = F.flow → e.lift = F.base.lift →
    (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
    ∃ ρ > (0:ℝ), cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
    ∀ {I K : Set (Time)}, IsOpen I → IsCompact K → K ⊆ I →
    FlightFrameSeparable I (flightFrameFrequency F χ) (fun k => (‖k‖:ℂ)) →
    ∀ {N : ℕ} {G : Component → Component → Fin (N+1) → Time → Symbol},
    (∀ i j r, FlightFrameSeparable I (G i j r) 0) →
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧
    ∀ {R : ℝ}, 1 ≤ R → ∀ {d : ℝ}, 0 < d → ∀ T₀ : ℕ → ℝ, (∀ i, 0 ≤ T₀ i) →
    ∀ n : ℕ, ∀ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) → ∀ m : ℕ, ∃ L ≥ (1:ℝ),
    ∀ M ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ l : ℝ in atTop,
    let H := fun t z i j => flightFrameWindowSeries l (fun r => G i j r t) z
    (∀ i j k, ContinuousOn (fun q : (Time) × Phase => iteratedFDeriv ℝ k (H q.1 q.2 i j) 0)
      (K ×ˢ univ)) ∧
    (∀ t ∈ K, ∀ z : Phase, ∀ k : ℕ, ∀ i j, PilotGrazingSymbolBounds l d k 0 0 T (H t z i j) ∧
      (G i j 0 t z.1 z.2 = 0 → ‖H t z i j 0‖ ≤ l⁻¹)) ∧
    ∀ {V : In}, (∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k)) →
    ∀ {θ t}, (θ,t) ∈ K → θ ∈ cthickening ρ (closedBall center B.r) → |t| < τ →
    ∀ {y p : Space3}, y ≠ 0 → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ {d₀ : ℝ}, 0 < d₀ → ∀ {A : Phase → ℂ},
    (∀ z ∈ ball (0:Phase) d₀, A z =
      (ScalarModel.Stations.coneFrequency (B.D θ).g t (y+z.1) (p+z.2) : ℂ)) →
    PilotGrazingSymbolBounds l d n 2 0 (T₀+T) A →
    ∀ {v w}, FlightFrameSymbol n S l y p A (H (θ,t) (y,p)) v w →
    ∃ u : Slots, (∀ i, FlightFrameMoment l p m (u i) L) ∧ v = V u ∧
    let W := V (flightFrameGeneratorOp l (flightFrameFrequency F χ (θ,t))
      (fun i j r => G i j r (θ,t)) u)
    let a := F.flow (energyData c (seedLabel c χ θ)) t
    ∀ {Y P' : FrameOp} {Q : List (Factor)} {U : Tangent}, FlightFrameAt b R Y Q U → ‖P'‖ ≤ R →
    let P := flightFrameInverse Y Q
    ∀ {η : ℂ}, ‖η‖ = 1 → ∀ {z : Amp} (hz : Amplitude z), amplitudePoint hz = v →
    ∀ {r : ℕ}, r < n →
    FlightFrameResidual c a (e.lift a) (flightFrameRestore c l (P (η • v)))
      (flightFrameRestore c l (P' (η • v) + P (η • (-Complex.I • W)))) (M*(l⁻¹)^(2*r+20)) →
    normAmp (flightFrameVelocity c l P P' η v w -
      vectorField (F.gradient.linearization a (flightFrameSeed c U l (η • z)))) ≤ C*(l⁻¹)^r := by
  obtain ⟨cap,hcap,hs⟩ := flight_frame_spatial_velocity F hτ
  refine ⟨cap,hcap,?_⟩
  intro x e χ hχ b center B hFlow hLift hSmall
  obtain ⟨ρ,hρ,hIn,price⟩ := hs B hFlow hLift hSmall
  refine ⟨ρ,hρ,hIn,?_⟩
  intro I K hI hK hKI hF N G hG
  obtain ⟨T,hT,hWindow⟩ := flight_frame_window_bounds hI hK hKI hF hG
  refine ⟨T,hT,?_⟩
  intro R hR d hd T₀ hT₀ n S hS m
  have hU : ∀ i, 0 ≤ (T₀+T) i := fun i => add_nonneg (hT₀ i) (hT i)
  have hTU : T ≤ T₀+T := fun i => le_add_of_nonneg_left (hT₀ i)
  obtain ⟨C,hC,L,hL,read⟩ := flight_frame_window_generator
    (I := I) (F := flightFrameFrequency F χ) (a := fun k => (‖k‖:ℂ)) (G := G)
    c hR n hd (T₀+T) hU S hS m
  refine ⟨L,hL,?_⟩
  intro M hM
  obtain ⟨A₀,hA₀,velocity⟩ := price hR hM n n hd 0 T T hT hT S hS
  refine ⟨C+A₀,le_add_of_nonneg_of_le hC hA₀,?_⟩
  filter_upwards [hWindow,eventually_ge_atTop (1:ℝ)] with l h hl
  intro H
  refine ⟨h.1,fun t ht z k => (h.2 t ht z d k).2,?_⟩
  intro V hV θ t ht hθ hτ' y p hy hp hp' d₀ hd₀ A hA hBound v w hw
  obtain ⟨hD,hH⟩ := h.2 (θ,t) ht (y,p) d n
  have he := flight_frame_cone_germ F B hFlow hLift (hIn hθ).1 (abs_lt.mp hτ')
    hy hp hp' hd₀ hA
  obtain ⟨u,hu,hv,hW,transfer⟩ := read hV hl hI (hKI ht) hF hG y p A hBound
    (flight_frame_symbol_enlarge hl le_rfl hT hTU hD)
    (fun i j => flight_frame_symbol_enlarge hl le_rfl hT hTU (hH i j).1) he hw
  refine ⟨u,hu,hv,?_⟩
  intro W a Y P' Q U hFrame hP' P η hη z hz heq r hr hResidual
  apply transfer (hFrame.inverse (zero_le_one.trans hR)).1 hη
    (vectorField_amplitude_bound (F.gradient.linearization_X _ _)).1 hr
  apply velocity r hl hτ' θ hθ le_rfl hD (fun i j => (hH i j).1) hW hFrame hP' η hη hz heq
  rw [← heq]
  refine (flight_frame_residual_restore c a (e.lift a) hFrame l η hz W P' _).mpr ?_
  rw [heq]
  exact hResidual

end QG.Scalar.Fields
