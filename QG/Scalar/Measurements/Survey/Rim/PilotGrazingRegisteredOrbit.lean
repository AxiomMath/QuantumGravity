import QG.Scalar.Geometry.Flow.TangentKernel
import QG.Scalar.Measurements.Stations.Variation.StationEnergyFamily
import QG.Scalar.Measurements.Stations.Optics.SeedPrior

/-! A common signed tangent strip chosen before the seed box or the pilot. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry Canonical.Stations QG.Scalar.Laboratory.PilotGrazingAmbient

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

/-- Reserve the common order-six cap before the geometry. The orbit bound
includes the negative dates needed for the signed tangent equation. -/
theorem pilotGrazing_orbitCap (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ d A δ cap : ℝ, F.TangentWindow d A ∧ δ ∈ Ioc 0 d ∧ 4*τ < F.time/δ ∧
      0 < cap ∧ ∀ z : Label, xNorm 6 (energyData c z) < cap →
        let y := energyData c z
        SmoothEnergy y ∧ xNorm 6 y ≤ δ ∧ ∀ s, |s| ≤ τ → xNorm 6 (F.flow y s) ≤ δ := by
  obtain ⟨d,A,W⟩ := F.tangent_window
  have hTime := F.sizes.2.1
  have hGrowth : 1 ≤ F.growth := F.bound_ge_one.trans F.sizes.2.2.1
  have hGrowthPos : 0 < F.growth := zero_lt_one.trans_le hGrowth
  let δ := min d (F.time/(8*τ))
  have hδ : 0 < δ := lt_min W.positive (div_pos hTime (by positivity))
  have hδd : δ ≤ d := min_le_left ..
  let cap := δ/F.growth
  have hcap : 0 < cap := div_pos hδ hGrowthPos
  have hcapδ : cap ≤ δ := div_le_self hδ.le hGrowth
  have hLong : 4*τ < F.time/δ := by
    apply (lt_div_iff₀ hδ).mpr
    calc
      4*τ*δ ≤ 4*τ*(F.time/(8*τ)) := mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)
      _ = F.time/2 := by
        field_simp
        norm_num
      _ < F.time := half_lt_self hTime
  refine ⟨d,A,δ,cap,W,⟨hδ,hδd⟩,hLong,hcap,?_⟩
  intro z hz y
  have hy : SmoothEnergy y := CarrierLabels.smoothLabels c z
  have hsize : cap ∈ Ioc 0 F.size := ⟨hcap,hcapδ.trans (hδd.trans W.small)⟩
  have hStrip : τ ≤ F.time/cap := by
    have ht : τ ≤ F.time/δ := (show τ ≤ 4*τ by linarith).trans hLong.le
    exact ht.trans (div_le_div_of_nonneg_left hTime.le hcap hcapδ)
  refine ⟨hy,hz.le.trans hcapδ,fun s hs => ?_⟩
  exact ((F.dynamics hy hz.le hsize).2.2 s (hs.trans hStrip)).1.trans_eq (by
    dsimp only [cap]
    field_simp)

/-- Retain the energy boxes and carry the common signed orbit on each
positive member at the same preselected order-six cap. -/
theorem prescribed_grazingOrbit_boxes (hχ : Completion χ) (F : EinsteinFlow c)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hSize : e.small ≤ F.size) (hRadius : e.radius ≤ F.base.radius)
    (ht : e.time ≤ F.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen F e M) (hτ : 0 < τ) :
    ∃ d A δ : ℝ, F.TangentWindow d A ∧ δ ∈ Ioc 0 d ∧ 4*τ < F.time/δ ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,a), B.r = r ∧
            (StationConeControl (B.D (0,a)) ∧ StationSourceKernel (B.D (0,a)) ∧
              Nonempty (StationEnergyFamily (B.D (0,a)) false)) ∧
            ∀ θ ∈ closedBall (Real.pi*c.G*η^2,a) r,
              StationConeControl (B.D θ) ∧ StationSourceKernel (B.D θ) ∧
                Nonempty (StationEnergyFamily (B.D θ) true) ∧
                (let y := energyData c (seedLabel c χ θ)
                 SmoothEnergy y ∧ xNorm 6 y ≤ δ ∧ ∀ s, |s| ≤ τ → xNorm 6 (F.flow y s) ≤ δ) := by
  obtain ⟨d,A,δ,cap,W,hδ,hTime,hcap,orbit⟩ := pilotGrazing_orbitCap F hτ
  refine ⟨d,A,δ,W,hδ,hTime,?_⟩
  filter_upwards [prescribed_energy_boxes hχ F hFlow hLift hSize hRadius ht hGreen hτ hcap] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r hr
  obtain ⟨B,rfl,hVac,hPos⟩ := hr
  refine ⟨B,rfl,hVac,fun θ hθ => ?_⟩
  obtain ⟨hCone,hKernel,hEnergy,hSmall⟩ := hPos θ hθ
  have hz := B.label θ (B.covers hθ)
  exact ⟨hCone,hKernel,hEnergy,by rw [← hz]; exact orbit (B.z θ) hSmall⟩

/-- The assembled prior takes its labels from the prescribed open box. -/
theorem SeedBox.pilotGrazing_priorLabel {H : Harmonics} {C₀ : ℝ}
    (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) (θ : (B.prior hτ V I hI).box) :
    (B.prior hτ V I hI).z θ.val = seedLabel c χ θ.val :=
  B.label _ (B.covers θ.property)

/-- Every powered date of the assembled prior lies strictly inside the short strip. -/
theorem SeedBox.pilotGrazing_priorTime {H : Harmonics} {C₀ : ℝ}
    (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) : (B.prior hτ V I hI).time ≤ τ := by
  change τ/2 ≤ τ
  exact (half_lt_self hτ).le

end QG.Scalar.Measurements.Stations
