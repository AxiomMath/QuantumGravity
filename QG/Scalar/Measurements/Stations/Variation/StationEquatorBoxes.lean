import QG.Scalar.Measurements.Stations.Variation.StationEquatorSource
import QG.Scalar.Measurements.Stations.Variation.SourceKernel

/-! The two equatorial source families on one prescribed ball. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory QG.Scalar.Geometry
open private eventually_seed_small from QG.Scalar.Measurements.Stations.Variation.SourceKernel

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {τ : ℝ}

/-- The extra order-six cap may be chosen for the battery and graph
estimates. Intersect it with the signed wait and the equatorial jet
thresholds before any positive centre or radius is fixed. -/
theorem prescribed_equator_boxes (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    (hτ : 0 < τ) {cap : ℝ} (hcap : 0 < cap) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,a), B.r = r ∧
          (WardAtEquator (B.D (0,a)) ∧ StationSourceKernel (B.D (0,a)) ∧
            Nonempty (StationEquatorFamily (B.D (0,a)))) ∧
          ∀ θ ∈ closedBall (Real.pi*c.G*η^2,a) r,
            WardAtEquator (B.D θ) ∧ StationSourceKernel (B.D θ) ∧
              Nonempty (StationEquatorFamily (B.D θ)) ∧ xNorm 6 (energyData c (B.z θ)) < cap := by
  obtain ⟨d,hpos,hfamilies⟩ := stationEquator_sources G hLift hRadius hGreen
  filter_upwards [self_mem_nhdsWithin,
    prescribed_kernel_boxes hχ G hFlow hLift hSize hRadius ht hGreen hτ] with a ha hA
  obtain ⟨δ,hδ,htime,hStrip⟩ := eventually_stripHistory e χ a hτ
  have hsmall := eventually_seed_small e χ a (lt_min hpos hcap)
  have hTogether := hStrip.and hsmall
  have hBall := eventually_prescribed_closedBall c (show 0 < a from ha)
    (hTogether.filter_mono nhdsWithin_le_nhds)
  filter_upwards [hA] with b hb
  filter_upwards [hb,hBall] with η hη hB
  obtain ⟨R,hR,_,_,h⟩ := hB
  filter_upwards [Ioo_mem_nhdsGT hR,hη] with r hr hrB
  obtain ⟨B,rfl,h₀,hθ⟩ := hrB
  have hf (θ : Param) (hv : θ ∈ B.V)
      (hs : let y := PilotGrazingAmbient.seedLabel c χ θ
        (Canonical.Regular e (stripHistory y τ) ∧ xNorm 6 (energyData c y) < δ) ∧
        xNorm 6 (energyData c y) < min d cap) :
      Nonempty (StationEquatorFamily (B.D θ)) ∧ xNorm 6 (energyData c (B.z θ)) < cap := by
    rw [← B.label θ hv] at hs
    exact ⟨hfamilies _ hτ (B.slab θ) hs.1.1 (lt_min_iff.mp hs.2).1 hδ htime hs.1.2,
      (lt_min_iff.mp hs.2).2⟩
  exact ⟨B,rfl,⟨h₀.1,h₀.2,(hf _ B.reference hTogether.self_of_nhds).1⟩,
    fun θ hθ' => ⟨(hθ θ hθ').1,(hθ θ hθ').2,
      hf θ (B.covers hθ') (h θ (closedBall_subset_closedBall hr.2.le hθ'))⟩⟩

end QG.Scalar.Measurements.Stations
