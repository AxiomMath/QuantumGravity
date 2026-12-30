import QG.Scalar.Fields.Flight.Ward.FlightFrameWardSigned
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardCutPower
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardGrid
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardProbes
import QG.Scalar.Measurements.Stations.Ward.StationWardOriginal

/-! Apply the signed probes of the ordered physical screen to
the original field. The tolerance depends only on the carrier
scale and the energy allowance after the screen has been fixed. -/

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

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem flight_frame_ward_cleared_estimate (hT : 0 < T) (hh : h < b)
    (cut : StationWaveWindow 0 T h ψ)
    (C : ∀ θ hθ, StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H₀ θ hθ))
    (hU : ∀ q ∈ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h, 0 ≤ q.1 ∧ q.1+q.2 ≤ b ∧ 0 ≤ q.2)
    (hG : FlightFrameWardSum (flightFrameWardGrid R hU E hLift hRadius) G)
    (he : ∀ i j w, ∀ q ∈ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) h, 0 < q.2 →
      G i j w q = q.2^P * flightFrameWardRead (C i.val i.property)
        (faceWardVariation (B.D i.val) w) j q) :
    ∃ l : ℕ, ∀ (J d : ℕ) (W : Param → FrameOp), FlightFrameWardProbes B D.F W T d →
      ∀ L ≥ (1:ℝ), ∃ Q > (1:ℝ), ∃ S ≥ (2:ℝ), ∃ A ≥ (0:ℝ), ∀ θ hθ,
        (C θ hθ).WardCleared T ψ (W θ) Q S A l P J d L := by
  obtain ⟨l,rate⟩ := hG.signed hT cut (Subset.refl _)
  refine ⟨l,?_⟩
  intro J d W probes L hL
  obtain ⟨Q,hQ,S,hS,ρ,hρ,price⟩ := probes L hL
  let packet := fun (i : ↥(closedBall center B.r)) (s : ℝ) (k : ℤ) (w u : Label) =>
    S ≤ s ∧ (0 ≤ k ∨ 1+|(k:ℝ)| > Q*(1+s^2) ∨ Q*(1+|(k:ℝ)|) < 1+s^2) ∧
      FlightFrameWardPacket c (W i.val) s (ρ s) L w u
  have col := rate d packet (by
    intro l' a' Α f hf
    obtain ⟨M,hM,est⟩ := price l' a' hf
    refine ⟨M,hM,?_⟩
    intro i r hr n s _ k w u hp
    have hr' : r ∈ Icc (0:ℝ) (2*b) := ⟨hr.1,by linarith only [hr.2,hh,B.spans.1]⟩
    exact est i.val i.property r hr' n s hp.1 k hp.2.1 w u hp.2.2)
  obtain ⟨M,hM,est⟩ := col
  have hInv : 0 ≤ (Real.sqrt T)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨Q,hQ,S,hS,_,mul_nonneg hInv hM,?_⟩
  intro θ hθ j k s hs n q _ hk a ha z hz hz₁ supp y ε hε
  refine ⟨ρ s,hρ s hs,?_⟩
  intro w u _ _ hw hu ew eu E₀ Z Y
  let i : ↥(closedBall center B.r) := ⟨θ,hθ⟩
  have hp : packet i s k w u := ⟨hs,hk,a,ha,z,hz.1,hz₁,supp,hw,hu,ew,eu⟩
  have hs₀ : 0 ≤ s := le_trans (by norm_num) (hS.trans hs)
  have hq : 0 ≤ q^l := by dsimp only [q]; positivity
  filter_upwards with r hr
  have test (hrh : r ≤ h) := est i j r ⟨hr.1.le,hrh⟩ s hs₀ k w u hp
  have hm := mul_nonneg hq (mul_nonneg hM (pow_nonneg (inv_nonneg.mpr hs₀) d))
  have hcol := flight_frame_ward_cut_power (P := P) (F := G i j w) (G := G i j u)
    (Z := Z) (Y := Y) hT cut hr.1 k
    (fun hrh => hG.slice (Subset.refl _) i j w ⟨hr.1.le,hrh⟩)
    (fun hrh => hG.slice (Subset.refl _) i j u ⟨hr.1.le,hrh⟩)
    (fun hrh t ht => ⟨he i j w (t,r) ⟨ht,hr.1.le,hrh⟩ hr.1,
                        he i j u (t,r) ⟨ht,hr.1.le,hrh⟩ hr.1⟩) hm test
  refine hcol.trans ?_
  rw [mul_left_comm,← mul_assoc (Real.sqrt T)⁻¹ M]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) hq

end QG.Scalar.Fields
