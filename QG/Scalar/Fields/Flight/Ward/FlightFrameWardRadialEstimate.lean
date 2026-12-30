import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEnergyJets
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardRadialSupport
import QG.Scalar.Measurements.Stations.Ward.StationWardOriginal

/-! A zero-axis representative for each annular label suffices
to recover a full radial power for every time derivative. -/

noncomputable section

open Filter Set MeasureTheory Metric
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {τ b : ℝ} {χ : Test} {θ : Param} {hχ : Completion χ} {a : ℝ} {center : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ center}
  {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
  {T d : ℝ} {ψ : QuotientPoint → ℝ}

open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)

variable {R : StationRankBox D B} {h : ℝ}
  {H₀ : ∀ θ ∈ closedBall center B.r, Amp → FaceAffineL2 (B.D θ).B}
  {G : ↥(closedBall center B.r) → ModeIndex → Label → QuotientPoint → ℝ}
  {P : ℕ} {E : StationaryEnergy c} {hLift : e.lift = E.lift} {hRadius : e.radius ≤ E.radius}

theorem flight_frame_ward_radial_estimate (hTb : T ≤ b) (cut : StationWaveWindow 0 T h ψ)
    (C : ∀ θ hθ, StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H₀ θ hθ))
    (hU : ∀ q ∈ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h, 0 ≤ q.1 ∧ q.1+q.2 ≤ b ∧ 0 ≤ q.2)
    (hG : FlightFrameWardSum (flightFrameWardGrid R hU E hLift hRadius) G)
    (he : ∀ i j w, ∀ q ∈ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h, 0 < q.2 →
      G i j w q = q.2^P * flightFrameWardRead (C i.val i.property)
        (faceWardVariation (B.D i.val) w) j q) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ A ≥ (0:ℝ), ∀ θ hθ, (C θ hθ).WardRadial ψ n m A := by
  intro n
  obtain ⟨m,A,hA,est⟩ := flight_frame_ward_energy_jets R (isCompact_Icc.prod isCompact_Icc)
    hU E hLift hRadius hG (P+1) n
  refine ⟨m,A,hA,?_⟩
  intro θ hθ w hw j Z
  let i : ↥(closedBall center B.r) := ⟨θ,hθ⟩
  obtain ⟨Y,_,axis,read⟩ := flight_frame_ward_representative (C θ hθ) hw j
  refine flight_frame_ward_radial_support (P := P) (F := G i j w) (Y := Y) cut
    (mul_nonneg hA (xNorm_nonneg m (energyData c w))) (by positivity : 0 < (1+(j.degree:ℝ))^n)
    (fun _ hq => hG.smooth i j w hq) (est i j w)
    (fun t ht => axis t ⟨ht.1,ht.2.trans hTb⟩) ?_
  intro q hq hr
  obtain ⟨ht,hb,_⟩ := hU q hq
  exact ⟨he i j w q hq hr,read q ht hb hr⟩

end QG.Scalar.Fields
