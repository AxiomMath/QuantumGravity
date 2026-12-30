import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCompare
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCore
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMotion
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMargin

/-! The signed adjoint equation and the strict optical frequency
gap on one physical pair, with the smallness threshold independent
of the requested order of decay. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint}

open scoped InnerProductSpace

set_option backward.isDefEq.respectTransparency false

theorem flight_frame_time_evolution (F : EinsteinFlow c) (hτ : 0 < τ)
    {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) :
    ∃ cap₀ > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O Q},
      StationOpticalPair B (2*b) ε cap O Q → cap ≤ cap₀ →
      e.flow = F.flow → e.lift = F.base.lift →
    ∃ I : Set (Time), IsOpen I ∧ closedBall center B.r ×ˢ Ioo (-τ) τ ⊆ I ∧
      FlightFrameDegree I 1 (flightFrameFrequency F χ) (fun k => (‖k‖:ℂ)) ∧
    ∃ δ > (0:ℝ), (∀ θ ∈ closedBall center B.r, ∀ s ∈ Icc 0 b, ∀ r ∈ Icc 0 (2*b),
      let f := fun q => Q (θ,q)
      let t := fderiv ℝ f (s,r) (1,0)
      let y := f (s,r)
      δ ≤ t.1 ∧ ∀ a : Space3, ‖a‖ = 1 → ∀ k : Space3, 1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 →
        δ ≤ t.1 * (flightFrameFrequency F χ (θ,y.1) (y.2 • a) k).re - t.2 * ⟪a,k⟫_ℝ) ∧
    ∃ p : Time → Function3, FlightFrameCoefficient I p ∧
      (∀ θ ∈ closedBall center B.r, ∀ z : Space3, z ≠ 0 →
        p (θ,0) z = Real.log ((B.A θ).ψ (0,‖z‖)^4)) ∧
    (∀ θ ∈ closedBall center B.r, ∀ v, SmoothEnergy v →
      F.tangent (energyData c (B.z θ)) v 0 =ᵐ[volume] v) ∧
    ∀ {σ : ℝ}, 0 < σ → σ < τ → ∀ m : ℕ,
    ∃ (n : ℕ) (P : Fin n → Time → Space3 → Space3 → Mat)
      (g : Fin n → Param → ℝ → Factor)
      (G : Component → Component → Fin (n+1) → Time → Symbol),
      (∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i)) ∧
      (∀ i j r, FlightFrameSeparable I (G i j r) 0) ∧
      let a := pilotGrazingCorrections g
      let W := flightFrameTimeUndo p a
      (∀ i, FlightFramePacket (closedBall center B.r ×ˢ Icc (-σ) σ)
        (fun t _ u => U (W t.1 t.2 (V u)) i)) ∧
      ∃ M : ℕ, ∃ D ≥ (1:ℝ), ∀ θ ∈ closedBall center B.r,
        (∀ t, |t| ≤ σ → ‖W θ t‖ ≤ D ∧
          (∀ u, W θ t u = stationWaveUndo (pilotGrazingLogOp (p (θ,t)))
            ((a θ).map fun f => f t) u) ∧
          (∀ u v, (⟪W θ t u,W θ t v⟫_ℂ).im = (⟪u,v⟫_ℂ).im) ∧
            Function.Surjective (W θ t)) ∧
        FlightFrameTimeFlow F χ (energyData c (B.z θ)) V (W θ) G θ σ D m M := by
  obtain ⟨d,hd,K,_,hcore⟩ := flight_frame_time_core F hτ
  obtain ⟨a,ha,make⟩ := flight_frame_time_motion F hτ hU hV hVU
  refine ⟨min d a,lt_min hd ha,?_⟩
  intro x e χ hχ b center B ε cap O Q A hcap hFlow hLift
  obtain ⟨I,hI,hSub,hFreq,p,hp,hp₀,load⟩ :=
    make A (hcap.trans (min_le_right ..)) hFlow hLift
  obtain ⟨δ,hδ,gap⟩ := flight_frame_time_margin F A hFlow hLift hSub hFreq
  have hc (θ) (hθ : θ ∈ closedBall center B.r) :=
    @hcore (energyData c (B.z θ)) (CarrierLabels.smoothLabels c (B.z θ))
      (((A.small.size θ hθ).le.trans hcap).trans (min_le_left ..))
  refine ⟨I,hI,hSub,hFreq,δ,hδ,gap,p,hp,hp₀,?_,?_⟩
  · intro θ hθ v hv
    obtain ⟨⟨_,_,solved⟩,_⟩ := hc θ hθ (t := 0) (by simpa using hτ.le)
    exact solved.initial v hv
  intro σ hσ hστ m
  obtain ⟨P,g,G,hg,hG,hPacket,N,C,_,hMotion⟩ := load hσ hστ m
  refine ⟨_,P,g,G,hg,hG,?_⟩
  have hXI : closedBall center B.r ×ˢ Icc (-σ) σ ⊆ I :=
    fun q hq => hSub ⟨hq.1,abs_lt.mp ((abs_le.mpr hq.2).trans_lt hστ)⟩
  constructor
  · intro i
    apply (hPacket i).congr
    intro t ht l _ u
    have he := (flight_frame_time_column F χ hI hp hg V G (θ := t.1) (t := t.2)
      (hXI ht)).2.2 l u
    rw [he]
    rfl
  refine flight_frame_time_compare (K := K) (C := C) (N₀ := N)
    hI hp hg hU hVU (isCompact_closedBall ..) hXI ?_ hPacket ?_
  · intro θ hθ t ht
    exact hc θ hθ (ht.trans hστ.le)
  · intro θ hθ t ht l hl k hk hk' u L hL hu
    exact (hMotion θ hθ t ht hl k hk hk' hL hu).2.2.2

end QG.Scalar.Fields
