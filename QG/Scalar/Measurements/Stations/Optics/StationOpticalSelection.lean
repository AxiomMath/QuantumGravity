import QG.Scalar.Measurements.Stations.Optics.StationOpticalData
import QG.Scalar.Measurements.Stations.Variation.StationEquatorSource

/-! One prescribed box, a concentric comparison cone and the equatorial families for both. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open QG.Boson Canonical.Null
open Barriers (modes)
open MeasureTheory
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b d τ ε : ℝ} {p θ : Param}

private theorem prescribed_probe_box (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    (hτ : 0 < τ) {cap : ℝ} (hcap : 0 < cap) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,a), B.r = r ∧
        (∃ D : Diamond e b 0, HEq D (B.D (0,a)) ∧
          ∀ C ≥ B.C, Nonempty (Inverse modes D false C)) ∧
        Nonempty (StationProbeBox B cap) := by
  filter_upwards [prescribed_probe_inverse hχ G hFlow hLift hSize hRadius ht hGreen hτ hcap]
    with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r hr
  obtain ⟨B,rfl,hVac,h⟩ := hr
  choose W hSigned hCompare using fun θ hθ => (h θ hθ).2.2.2.2
  exact ⟨B,rfl,hVac,⟨W,fun θ hθ => (h θ hθ).1,fun θ hθ => (h θ hθ).2.1,
    fun θ hθ => (h θ hθ).2.2.1,fun θ hθ => (h θ hθ).2.2.2.1,hSigned,hCompare⟩⟩

private def enlargeCap {B : SeedBox e hχ b τ p} {a m : ℝ}
    (R : StationProbeBox B a) (ham : a ≤ m) : StationProbeBox B m where
  family := R.family
  control := R.control
  kernel := R.kernel
  size := fun θ hθ => (R.size θ hθ).trans_le ham
  strip := R.strip
  signed := R.signed
  comparison := R.comparison

/-- The shift from b to 2b preserves the eventual radius filter. -/
private theorem twice_tendsto : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr ?_⟩
  · have h : Continuous (fun r : ℝ => 2*r) := by fun_prop
    simpa only [mul_zero] using (h.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos (by norm_num : (0:ℝ) < 2) (show 0 < r from hr)

/-- The two radii use exactly the same shape, positive centre, prior
radius, background, slab and harmonics. The optical system is chosen
even before b. An additional order-six cap can be imposed at the start. -/
theorem prescribed_optical_pair (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    (hτ : 0 < τ) {cap : ℝ} (hcap : 0 < cap) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ (ε : ℝ) (O : Set Param) (F : Param × QuotientPoint → QuotientPoint),
      StationOpticalDomain e χ τ ε O F ∧
      ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
        ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,a), B.r = r ∧
          Nonempty (StationOpticalPair B (2*b) ε cap O F) := by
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
  obtain ⟨ε,O,F,hF,ho⟩ := stationOpticalRegistered G hFlow hLift χ a hτ
  have hCover := eventually_prescribed_closedBall c (show 0 < a from hap)
    (Q := fun θ => θ ∈ O) ho
  refine ⟨ε,O,F,hF,?_⟩
  filter_upwards [ha,twice_tendsto.eventually ha,Ioo_mem_nhdsGT
    (div_pos (lt_min hτ hF.width) (by norm_num : (0:ℝ) < 4))] with b hb hb' hb₄
  have hRange := (lt_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp hb₄.2
  obtain ⟨hτ',hε⟩ := lt_min_iff.mp hRange
  filter_upwards [hb,hb',hCover] with η hη hη' hy
  obtain ⟨ρ,hρ,_,_,hSub⟩ := hy
  filter_upwards [hη,hη',Ioo_mem_nhdsGT hρ] with r hr hr' hSmall
  obtain ⟨B,hB,hVac,⟨S⟩⟩ := hr
  obtain ⟨L,hL,_,⟨T⟩⟩ := hr'
  have hCov : closedBall (Real.pi*c.G*η^2,a) B.r ⊆ O := by
    rw [hB]
    exact fun y h => hSub y (closedBall_subset_closedBall hSmall.2.le h)
  refine ⟨B,hB,⟨L,hL.trans hB.symm,hF,hCov,enlargeCap S hm',enlargeCap T hm',
    by linarith,⟨by linarith [hb₄.1],by linarith⟩,?_,hVac⟩⟩
  intro θ hθ q D hSlab
  obtain ⟨hk',hδ'⟩ := lt_min_iff.mp ((lt_min_iff.mp (S.size θ hθ)).2)
  exact hE D hτ hSlab (S.strip θ hθ) hk' ⟨hδ,min_le_left ..⟩ hTime hδ'

end QG.Scalar.Measurements.Stations
