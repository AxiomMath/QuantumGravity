import QG.Scalar.Measurements.Stations.Ward.StationWardMatch
import QG.Scalar.Measurements.Stations.Ward.StationWardOuter
import QG.Scalar.Measurements.Stations.Ward.StationWardSynthesis
import QG.Scalar.Measurements.Stations.Rays.StationRayCauchy

/-! One signed upper estimate at a larger radius for the two marked boxes. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null QG.Scalar.Laboratory Fields QG.Scalar.Geometry
open private stationWardFour from QG.Scalar.Measurements.Stations.Ward.StationWardOuter

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ a b d : ℝ} {p : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}

/-- A single price at b works on every smaller box at the same centre
and for every Ward family there. -/
theorem StationRankBox.wardRestriction (R : StationRankBox D B)
    (hb : 0 < b) {cap : ℝ} (A : StationProbeBox B cap)
    {H : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B}
    (hH : ∀ θ hθ, FlightWardOn (B.D θ) hχ θ τ (H θ hθ))
    {K : ℝ} (hK : 1 ≤ K) (bound : ∀ θ hθ, ∀ C : StationRankCone D B θ
      (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H θ hθ), C.CanonicalBound K)
    {N : ℝ} (hN : 1 ≤ N)
    (tests : ∀ θ hθ, ∃ C : StationRankCone D B θ
      (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H θ hθ), C.WardTests N)
    (hd : d < b) {Z : SeedBox e hχ d τ p} (hr : Z.r ≤ B.r)
    {T : ∀ θ ∈ closedBall p Z.r, Amp → FaceAffineL2 (Z.D θ).B}
    (hT : ∀ θ hθ, FlightWardOn (Z.D θ) hχ θ τ (T θ hθ))
    (R₀ : StationRankBox D Z) : R₀.curvedWeights T := by
  let M := max N (((1+2*b)*N*Real.sqrt (5*K)) * Real.sqrt K)
  have hM : 1 ≤ M := hN.trans (le_max_left ..)
  have hL : 1 ≤ max (1+b) (Real.sqrt 5) :=
    (le_add_of_nonneg_right hb.le).trans (le_max_left ..)
  refine ⟨b,hd,_,one_le_mul_of_one_le_of_one_le hM hL,?_⟩
  intro θ hθ
  have hθ' := closedBall_subset_closedBall hr hθ
  obtain ⟨C,test⟩ := tests θ hθ'
  obtain ⟨C₀⟩ := R₀.member θ hθ _ (hT θ hθ)
  refine ⟨C₀,?_⟩
  intro S P ho
  exact (R.wardWeights hθ' C hK (bound θ hθ' C) hN test A (hH θ hθ') S P ho
    (R.wardMatch hθ' C R₀ hθ C₀ hd.le S P ho)).2

/-- The two annular estimates use only the auxiliary outer cone. Its
smallness threshold and test prices can depend on the completion. -/
def StationWardEstimates (e : Canonical.Background x) (τ : ℝ) : Prop :=
  ∀ (χ : Test) (hχ : Completion χ), ∃ δ > (0:ℝ),
  ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ D : StationLowDomain e χ τ a,
  ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    let p : Param := (Real.pi*c.G*η^2,a)
    ∀ B : SeedBox e hχ b τ p, B.r = r → StationProbeBox B δ →
    ∀ (R : StationRankBox D B) (H : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B),
      (∀ θ hθ, FlightWardOn (B.D θ) hχ θ τ (H θ hθ)) →
      ∃ N ≥ (1:ℝ), ∀ θ hθ, ∃ C : StationRankCone D B θ
        (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H θ hθ), C.WardTests N

/-- Select the outer cone once at 4b. Its estimate precedes both
experimental boxes, all their densities and every angular truncation. -/
theorem StationWardEstimates.restrict (tests : StationWardEstimates e τ)
    (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M) (hτ : 0 < τ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ D : StationLowDomain e χ τ a,
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p : Param := (Real.pi*c.G*η^2,a)
      ∀ d ∈ Icc b (2*b), ∀ Z : SeedBox e hχ d τ p, Z.r = r →
      ∀ T : ∀ θ ∈ closedBall p Z.r, Amp → FaceAffineL2 (Z.D θ).B,
        (∀ θ hθ, FlightWardOn (Z.D θ) hχ θ τ (T θ hθ)) →
        ∀ R₀ : StationRankBox D Z, R₀.curvedWeights T := by
  obtain ⟨δ,hδ,estimate⟩ := tests χ hχ
  filter_upwards [estimate,stationWardOuter hχ G hFlow hLift hSize hRadius ht hGreen hτ hδ]
    with a ha select
  intro D
  filter_upwards [stationWardFour.eventually (ha D),select D,self_mem_nhdsWithin] with b hb first pos
  filter_upwards [hb,first] with η hη second
  filter_upwards [hη,second] with r hr outer
  obtain ⟨B,hB,⟨A⟩,R,K,hK,H,hH,bound⟩ := outer
  obtain ⟨N,hN,test⟩ := hr B hB A R H hH
  intro p d hd Z hZ T hT
  have hpos : 0 < b := pos
  exact R.wardRestriction (by positivity) A hH hK bound hN test
    (hd.2.trans_lt (by linarith)) (hZ.trans hB.symm).le hT

end QG.Scalar.Measurements.Stations
