import QG.Scalar.Measurements.NullFaces.Curvature.StationMarkedChart
import QG.Scalar.Measurements.NullFaces.Curvature.StationMarkedBondi
import QG.Scalar.Measurements.NullFaces.Curvature.StationEvenChart
import QG.Scalar.Measurements.NullFaces.Curvature.StationEvenGauge
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphZero
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeLeaf
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeTranslate
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine

/-! Independence of all the physical master readings from the extension of the marked chart. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory QG.Canonical.Null
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private seedMaster_graphRegular from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphZero
open private stationFluxAffine_image from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- Compare arbitrary Bondi moves of one signed Green pair. Only germs
of the two charts along the punctured marked face have to agree. -/
theorem stationMarkedRead {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param}
    (P E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hq : ∀ r ∈ Ioc 0 P.rim, P.q =ᶠ[𝓝 (0,r)] E.q) :
    let D := P.realize hχ hz
    let F := E.realize hχ hz
    Strict D C true → EqOn D.affine F.affine (Icc 0 P.rim) ∧ D.B = F.B ∧ Strict F C true ∧
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (W : SeedMasterMove E hχ hz (A-R))
        (H : Harmonics) (j : ModeIndex), EqOn (V.read H j) (W.read H j) (Ioo 0 D.B) := by
  intro D F hS
  have hrim := P.areal_rim.trans E.areal_rim.symm
  obtain ⟨fields,clock,hB,strict⟩ := stationMarkedChart D F hrim hq
  have hS' := strict C hS
  obtain ⟨_,_,first⟩ := seedMaster_graphRegular P hχ hz hS (by simp)
  obtain ⟨_,_,second⟩ := seedMaster_graphRegular E hχ hz hS' (by simp)
  refine ⟨clock,hB,hS',?_⟩
  intro J R A hR hA V W H j s hs
  rw [← stationFluxAffine_image D] at hs
  obtain ⟨r,hr,rfl⟩ := hs
  have hP : r ∈ Ioc 0 P.rim := Ioo_subset_Ioc_self hr
  have hE : r ∈ Ioc 0 E.rim := hrim ▸ hP
  have hD : (0,r) ∈ D.patch := D.chart.2.1 hP
  have hF : (0,r) ∈ F.patch := F.chart.2.1 hE
  have hChart := hq r hP
  rw [(first hR hA V H j).1 r hP,clock (Ioc_subset_Icc_self hP),(second hR hA W H j).1 r hE]
  by_cases hj : j.type = .odd
  · have hTranslate : D.q =ᶠ[𝓝 (0,r)] fun p => F.q (p.1+0,p.2) := by
      filter_upwards [hChart] with p hp
      rw [add_zero]
      exact hp
    have eq := stationProbeCurl_translate D F hD hF hTranslate H j (A-R).1
    simp only [SeedMasterMove.wave,hj,ite_true]
    exact ((P.stationProbeLeaf hχ hz hR hA V H j hj) hD).symm.trans
      (eq.trans ((E.stationProbeLeaf hχ hz hR hA W H j hj) hF))
  obtain ⟨hk,hv,hφ⟩ := fields r hP
  obtain ⟨regular,smooth,bondi⟩ := stationMarkedBondi P E hχ hz hF hChart hR hA W
  rw [stationEvenGauge P hχ hz hS hP hR hA V W.ξ regular smooth bondi H j hj,
    seedMasterBondiWave_move W true H]
  exact stationEvenChart P E hχ hz hChart hk hv hφ H _ j hj

end QG.Scalar.Measurements.Stations
