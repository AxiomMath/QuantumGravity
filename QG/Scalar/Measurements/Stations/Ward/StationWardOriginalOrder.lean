import QG.Scalar.Measurements.Stations.Ward.StationWardClearPole
import QG.Scalar.Measurements.Stations.Ward.StationWardJetsIndex
import QG.Scalar.Measurements.Stations.Ward.StationWardSpatialAverage

/-! Choose the energy order and decay exponent of the original
physical test before the screen and its label costs. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

/-- The low sum and every order of signed averages on the same family
of marked cones. Only the order-17 price enters the signed hypothesis. -/
theorem stationWardOriginalOrder (R : StationRankBox D B)
    (H : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B)
    (C : ∀ θ hθ, StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H θ hθ))
    {T h : ℝ} (ht : 0 < T) (hT : T < h) (hb : h < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T h ψ)
    (ordinary : ∀ n : ℕ, ∃ m : ℕ, ∃ A ≥ (0:ℝ), ∀ θ hθ, (C θ hθ).WardRadial ψ n m A)
    (l P : ℕ) :
    (∃ (m : ℕ) (K : ℝ), ∀ θ hθ, (C θ hθ).WardLow ψ m K) ∧
    ∀ N : ℕ, ∃ J ≥ 17, ∃ d : ℕ, ∀ (W : Param → FrameOp) {V : ℝ}, 1 ≤ V →
      (∀ θ ∈ closedBall p B.r, ‖W θ‖ ≤ V) →
      (∀ L ≥ (1:ℝ), ∃ Q > (1:ℝ), ∃ S ≥ (2:ℝ), ∃ A ≥ (0:ℝ), ∀ θ hθ,
        (C θ hθ).WardCleared T ψ (W θ) Q S A l P J d L) →
      ∀ L : ℕ → ℝ, (∀ j, 1 ≤ L j) →
        ∃ Q > (1:ℝ), ∃ A > (0:ℝ), ∀ θ hθ, (C θ hθ).WardAverage T ψ (W θ) Q A N J (L J) := by
  constructor
  · obtain ⟨m,A,hA,two⟩ := ordinary 2
    obtain ⟨K,_,low⟩ := stationWardJetsLow (A*b)
    exact ⟨m,K,fun θ hθ => low ((two θ hθ).jets hA cut hb)⟩
  intro N
  obtain ⟨m,A,hA,order⟩ := ordinary (N+1)
  have hpos := ht.trans (hT.trans hb)
  obtain ⟨K,hK,index⟩ := stationWardJetsIndex ht cut (N+1) (mul_nonneg hA hpos.le)
  let J := max 17 m
  let d := 2*((J+1)*(l+N))
  refine ⟨J,le_max_left ..,d+(d+2*(J+1))*P,?_⟩
  intro W V hV norm cleared L hL
  let price := Real.sqrt c.hbar * (1+V)
  have hprice : 0 ≤ price := by dsimp only [price]; positivity
  have lower : 1 ≤ price + L J := (hL J).trans (le_add_of_nonneg_left hprice)
  obtain ⟨Q,hQ,S,hS,B₀,hB,physical⟩ := cleared _ (lower.trans (le_add_of_nonneg_left hprice))
  obtain ⟨M,hM,remove⟩ := stationWardClearPole c ht cut l P J d (le_max_left ..) hA hB lower
  obtain ⟨U,hU,average⟩ := stationWardSpatialAverage N l J hK.le hM hS (hL J)
  refine ⟨Q,hQ,U,hU,?_⟩
  intro θ hθ
  have radial := order θ hθ
  have spatial := remove hb hS (le_max_right ..) (norm θ hθ) radial (physical θ hθ)
  exact average (le_max_right ..) le_rfl (norm θ hθ) (index (radial.jets hA cut hb)) spatial

end QG.Scalar.Measurements.Stations
