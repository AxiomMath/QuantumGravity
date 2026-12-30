import QG.Scalar.Measurements.Stations.Variation.SourceZeroSwitch
import QG.Scalar.Measurements.Stations.Variation.SeedWard

/-! The source kernel on the common vacuum and positive family. Both
implications use only the trace and lower bound needed for the inverse. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null QG.Scalar.Geometry QG.Scalar.Laboratory Fields

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b τ : ℝ} {χ : Test} {θ : Param} {D : Diamond e b z}

/-- Test the kernel on a single profile. The zero-read test for the
Green difference can be proved on pointwise zero data. -/
def StationSourceKernel (D : Diamond e b z) : Prop :=
  ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
    Green c D.g D.field D.slab J A false →
    ∀ {positive : Bool} {F : Profile}, energyDomain positive D.B F →
    (F = 0 → pureGauge D.g D.field D.domain b (A-R)) →
    ∀ {f : Amp}, Amplitude f → initialDual D J f →
    ∀ {C : ℝ}, 0 < C → halfNorm F / C ≤ normAmp f →
    (halfSq F = 0 ↔ sourceZero D J) ∧
      (sourceZero D J ↔ pureGauge D.g D.field D.domain b (A-R))

theorem seed_source_kernel (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (G : EinsteinFlow c)
    (hLift : e.lift = G.base.lift) (hRadius : e.radius ≤ G.base.radius)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 e.small) (htime : τ ≤ e.time/δ)
    (hsize : xNorm 6 (energyData c z) < δ)
    (h : StationConeControl (E.realize hχ hz)) :
    StationSourceKernel (E.realize hχ hz) := by
  let D := E.realize hχ hz
  intro J R A hJ hR hA positive F hF hg f hf hd C hC hlower
  have hz₀ := seed_sourceZero_of_pureGauge E hχ hz h hJ hR hA
  have hz₁ := fun hj => station_sourceZero_profile hJ hj G.base hLift hRadius
    (τ := τ) rfl hδ htime hsize hf hd hF hC hlower
  have he := faceHalfSq_zero_iff D.regular.2.2.2.2.2.2.1 hF
  exact ⟨⟨fun hzero => hz₀ (hg (he.mp hzero)),fun hj => (hz₁ hj).1⟩,
    ⟨fun hj => hg (hz₁ hj).2,hz₀⟩⟩

/-- The comparison wait size can be chosen before the box. Use an
arbitrarily long test wait to impose this extra smallness threshold. -/
private theorem eventually_seed_small (e : Canonical.Background x)
    (χ : Test) (a : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ θ : Param in 𝓝 (0,a),
      xNorm 6 (energyData c (PilotGrazingAmbient.seedLabel c χ θ)) < δ := by
  obtain ⟨d,hd',ht,h⟩ := eventually_stripHistory e χ a (div_pos e.positive.2.2.1 hd)
  have hle : d ≤ δ := (div_le_div_iff_of_pos_left e.positive.2.2.1 hd hd'.1).mp ht
  exact h.mono fun _ hθ => hθ.2.trans_le hle

/-- One box supplies signed solutions and the kernel for every compact
source on both faces. The lower bound is tested at just the source read. -/
theorem prescribed_kernel_boxes (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M) (hτ : 0 < τ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,a), B.r = r ∧
          (WardAtEquator (B.D (0,a)) ∧ StationSourceKernel (B.D (0,a))) ∧
          ∀ θ ∈ closedBall (Real.pi*c.G*η^2,a) r,
            WardAtEquator (B.D θ) ∧ StationSourceKernel (B.D θ) := by
  obtain ⟨δ,hδ,htime,hctrl⟩ := stationConeControl_small G hFlow hLift ht hτ
  filter_upwards [self_mem_nhdsWithin,
    prescribed_ward_boxes hχ G hFlow hLift hSize hRadius hGreen hτ] with a ha hA
  have hSmall := eventually_seed_small e χ a hδ.1
  have hBall := eventually_prescribed_closedBall c (show 0 < a from ha)
    (hSmall.filter_mono nhdsWithin_le_nhds)
  filter_upwards [hA] with b hb
  filter_upwards [hb,hBall] with η hη hB
  obtain ⟨R,hR,_,_,h⟩ := hB
  filter_upwards [Ioo_mem_nhdsGT hR,hη] with r hr hrB
  obtain ⟨B,rfl,h₀,hθ⟩ := hrB
  have hK (θ : Param) (hv : θ ∈ B.V)
      (hs : xNorm 6 (energyData c (PilotGrazingAmbient.seedLabel c χ θ)) < δ) :
      StationSourceKernel (B.D θ) := by
    rw [← B.label θ hv] at hs
    obtain ⟨E,hz,he⟩ := B.raw θ hv
    rw [← he]
    exact seed_source_kernel E hχ hz G hLift hRadius hδ htime hs (hctrl _ rfl hs)
  exact ⟨B,rfl,⟨h₀,hK _ B.reference hSmall.self_of_nhds⟩,
    fun θ hθ' => ⟨hθ θ hθ',hK θ (B.covers hθ') (h θ (closedBall_subset_closedBall hr.2.le hθ'))⟩⟩

end QG.Scalar.Measurements.Stations
