import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackEuler
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphResponse
import QG.Scalar.Measurements.NullFaces.Curvature.StationMasterGraphDensity

/-! Compact Ward sources are dense in the full characteristic energy
domain on the same marked chart as the signed incident family. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}

/-- Exact graph data with zero time derivative for all sufficiently small
positive slopes. The slope threshold precedes the finite target, and
the source precedes the regular displacement of the signed response. -/
theorem stationMaster_graphLift (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C positive → (positive = false → z = 0 ∧ θ.1 = 0) → StationConeControl D →
    ∃ t > 0, ∀ s ∈ Ioc 0 t, ∀ f : ModeIndex → ℝ → ℝ,
      (Function.support f).Finite → (∀ j, ContDiff ℝ ∞ (f j)) →
      (∀ j, tsupport (f j) ⊆ Ioo 0 P.rim) →
      ∀ (E : StationEquatorFamily D) (H : Harmonics), ∃ J : StationCompactSource D,
        ∀ V : SeedMasterMove P hχ hz (E.A J.slab-E.R J.slab),
          seedMasterGraphTrace s P.rim (V.wave positive H) f := by
  intro D hS hv hc
  obtain ⟨t,ht,hAnnular⟩ := seedMaster_annularFamily P hχ hz hS hv hc
  obtain ⟨w,hw,hResponse⟩ := seedMaster_graphResponse P hχ hz hS hv hc
  refine ⟨min t w,lt_min ht hw,?_⟩
  intro s hs f hFin hf hSupp E H
  obtain ⟨O,hStrip,A,hD,hModes⟩ := hAnnular s ⟨hs.1,(le_min_iff.mp hs.2).1⟩
  obtain ⟨Y,hY,hData,hZero⟩ := hModes f hFin hf hSupp
  obtain ⟨U⟩ := seedMaster_amplitudeFamily A hY hFin hf hSupp hZero
  have hRim : ∀ j, Y j =ᶠ[𝓝 (0,P.rim)] 0 := by
    simpa only [sub_self,mul_zero] using hZero P.rim (fun j =>
      notMem_tsupport_iff_eventuallyEq.mp fun h => (hSupp j h).2.false)
  obtain ⟨J,hJ⟩ := hResponse s ⟨hs.1,(le_min_iff.mp hs.2).2⟩ O hStrip A hD U H
    hRim (U.euler A H) E
  exact ⟨J,fun V => hData.of_germs (hJ V)⟩

/-- The same equatorial family gives energy density for every harmonic
basis on each marked member, including the vacuum and both low ranks. -/
theorem stationMaster_density (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C positive → (positive = false → z = 0 ∧ θ.1 = 0) →
    FacePolarCertified D → StationConeControl D → ∀ E : StationEquatorFamily D,
    ∃ (W : StationEnergyFamily D positive)
      (V : ∀ J : StationCompactSource D, SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab)),
      W.toStationEquatorFamily = E ∧ (∀ J H, W.read H J.val = (V J).read H) ∧
      ∀ (H : Harmonics) (F : Profile), energyDomain positive D.B F → ∀ ε > (0:ℝ),
        ∃ J, completeIn D J ∧ energyForm positive D.B (W.read H J-F) < ENNReal.ofReal ε := by
  intro D hS hv hD hc E
  obtain ⟨W,V,hW,hV,hDense⟩ := stationMaster_graphDensity P hχ hz hS hv hD E
  obtain ⟨t,ht,hLift⟩ := stationMaster_graphLift P hχ hz hS hv hc
  refine ⟨W,V,hW,hV,fun H => hDense H ?_⟩
  intro f hFin hf hSupp δ hδ
  have hs := lt_min ht hδ
  obtain ⟨J,hJ⟩ := hLift (min t δ) ⟨hs,min_le_left _ _⟩ f hFin hf hSupp W.toStationEquatorFamily H
  exact ⟨_,⟨hs,min_le_right _ _⟩,J,hJ (V J)⟩

end QG.Scalar.Measurements.Stations
