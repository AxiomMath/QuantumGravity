import QG.Scalar.Measurements.Stations.Optics.StationOpticalSelection
import QG.Scalar.Measurements.Stations.Optics.StationLowDomain

/-! Prescribed optical pairs in the chart of the chosen low domain. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open QG.Scalar.Geometry (EinsteinFlow)
open QG.Boson Canonical.Null QG.Scalar.Measurements.Stations

open private prescribed_probe_box twice_tendsto enlargeCap
  from QG.Scalar.Measurements.Stations.Optics.StationOpticalSelection

set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem flight_frame_ward_pair {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {τ : ℝ} (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    (hτ : 0 < τ) {cap : ℝ} (hcap : 0 < cap) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ D : StationLowDomain e χ τ a,
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p : Param := (Real.pi*c.G*η^2,a)
      ∃ B : SeedBox e hχ b τ p, B.r = r ∧
        Nonempty (StationOpticalPair B (2*b) D.ε cap D.O D.F) := by
  obtain ⟨k,hk,hE⟩ := stationEquator_sources G hLift hRadius hGreen
  let δ := min e.small (e.time/τ)
  have hδ : 0 < δ := lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hτ)
  have hTime : τ ≤ e.time/δ := by
    rw [le_div_iff₀ hδ,mul_comm]
    exact (le_div_iff₀ hτ).mp (min_le_right ..)
  let m := min cap (min k δ)
  have hm : 0 < m := lt_min hcap (lt_min hk hδ)
  have hm' : m ≤ cap := min_le_left ..
  filter_upwards [prescribed_probe_box hχ G hFlow hLift hSize hRadius ht hGreen hτ hm,
    self_mem_nhdsWithin] with a ha hap
  intro D
  have hCover := eventually_prescribed_closedBall c (show 0 < a from hap)
    (Q := fun θ => θ ∈ D.O) D.near
  filter_upwards [ha,twice_tendsto.eventually ha,Ioo_mem_nhdsGT
    (div_pos (lt_min hτ D.patch.width) (by norm_num : (0:ℝ) < 4))] with b hb hb' hb₄
  have hRange := (lt_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp hb₄.2
  obtain ⟨hτ',hε⟩ := lt_min_iff.mp hRange
  filter_upwards [hb,hb',hCover] with η hη hη' hy
  obtain ⟨ρ,hρ,_,_,hSub⟩ := hy
  filter_upwards [hη,hη',Ioo_mem_nhdsGT hρ] with r hr hr' hSmall
  obtain ⟨B,hB,hVac,⟨S⟩⟩ := hr
  obtain ⟨L,hL,_,⟨T⟩⟩ := hr'
  have hCov : closedBall (Real.pi*c.G*η^2,a) B.r ⊆ D.O := by
    rw [hB]
    exact fun y h => hSub y (closedBall_subset_closedBall hSmall.2.le h)
  refine ⟨B,hB,⟨L,hL.trans hB.symm,D.patch,hCov,enlargeCap S hm',enlargeCap T hm',
    by linarith,⟨by linarith [hb₄.1],by linarith⟩,?_,hVac⟩⟩
  intro θ hθ q V hSlab
  obtain ⟨hk',hδ'⟩ := lt_min_iff.mp ((lt_min_iff.mp (S.size θ hθ)).2)
  exact hE V hτ hSlab (S.strip θ hθ) hk' ⟨hδ,min_le_left ..⟩ hTime hδ'

end QG.Scalar.Fields
