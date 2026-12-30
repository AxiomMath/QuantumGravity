import QG.Scalar.Measurements.Stations.Ward.StationWardSampleRapid
import QG.Scalar.Measurements.Stations.Ward.StationWardSamplePackets
import QG.Scalar.Measurements.Stations.Ward.StationWardPacketEstimates

/-! All quantitative tests use one frame per mark at the chosen order.
Higher orders are needed only for smoothness at each fixed reading. -/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open private frame_enlarge from QG.Scalar.Fields.Flight.Screen.FlightFramePhysical

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p : Param}
    {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}

/-- The output is the pointwise part of StationWardPacketEstimates.
The low bound and the constants at order seventeen precede the mark. -/
theorem stationWardBox (R : StationRankBox D B)
    (H : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B)
    (C : ∀ θ hθ, StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H θ hθ))
    {T h : ℝ} (ht : 0 < T) (hT : T < h) (hb : h < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T h ψ)
    {m : ℕ} {K : ℝ} (low : ∀ θ hθ, (C θ hθ).WardLow ψ m K)
    (sample : ∀ N : ℕ, ∃ Q > (1:ℝ), ∃ A > (0:ℝ), ∀ θ hθ,
      ∃ F : Tangent, StationWaveFrame b A F ∧ StationWaveFrame b A (tangentInv F) ∧
        StationWardRegular F ∧ (C θ hθ).WardSample T ψ F Q A N) :
    ∃ Q > (1:ℝ), ∃ A > (0:ℝ), ∃ m : ℕ, ∀ θ hθ,
      ∃ (G : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H θ hθ))
        (F : Tangent), StationWaveFrame b A F ∧ StationWaveFrame b A (tangentInv F) ∧
        G.WardRapid T ψ ∧ G.WardPackets T ψ F Q A ∧ G.WardLow ψ m A := by
  have wide : StationWaveWindow 0 T b ψ :=
    ⟨cut.smooth,cut.compact,cut.bound,fun q hq =>
      let ⟨start,stop,cone⟩ := cut.support q hq
      ⟨start,stop,cone.trans hb⟩⟩
  obtain ⟨Q,hQ,A,hA,price⟩ := sample 17
  let L := max A (max (Real.sqrt b * A) K)
  have le : A ≤ L := le_max_left ..
  refine ⟨Q,hQ,L,hA.trans_le le,m,?_⟩
  intro θ hθ
  obtain ⟨F,forward,inverse,_,bound⟩ := price θ hθ
  refine ⟨C θ hθ,F,frame_enlarge forward le,frame_enlarge inverse le,?_,
    bound.packets ht (hT.trans hb) wide hA.le ((le_max_left ..).trans (le_max_right ..)),?_⟩
  · apply StationRankCone.wardSampleRapid ht (hT.trans hb) wide
    intro N
    obtain ⟨U,_,V,hV,test⟩ := sample N
    obtain ⟨F',_,_,regular,off⟩ := test θ hθ
    exact ⟨F',U,V,hV.le,regular,off⟩
  intro f hf small
  obtain ⟨Z,hZ,localBound⟩ := low θ hθ f hf small
  have hKL : K ≤ L := (le_max_right ..).trans (le_max_right ..)
  exact ⟨Z,hZ,fun J q hq pos => (localBound J q hq pos).trans
    (mul_le_mul_of_nonneg_right hKL (sq_nonneg _))⟩

end QG.Scalar.Measurements.Stations
