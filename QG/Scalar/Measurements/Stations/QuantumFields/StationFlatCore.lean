import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatForms
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatSum
import QG.Scalar.Measurements.NullFaces.Flux.FaceSourceExtensionWeight
import QG.Scalar.Measurements.NullFaces.Flux.PatchProfile

/-! The marked Fourier synthesis is an isometry for both face norms on the finite core. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical ContDiff ENNReal Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone
open private smoothList_sub from QG.Scalar.Measurements.NullFaces.Flux.PatchProfile
open private stationFlatSum_zero_ae from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatSum
open private norm_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {B : ℝ} {F G : Profile} {s t : Finset ModeIndex}

private theorem flatCore_data (hF : smoothList F (Ioo 0 B)) (j : ModeIndex) :
    ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧ tsupport (F j) ⊆ Ioo 0 B := by
  obtain ⟨K,hK,hSub,hSupp⟩ := hF.1
  exact ⟨contDiff_infty.mpr (hF.2.1 j),hK.of_isClosed_subset isClosed_closure (hSupp j),
    (hSupp j).trans hSub⟩

/-- The upper tip of the marking band is used only via the phase at twice its center.
All finite profile supports lie inside the physical affine interval. -/
theorem stationFlat_core (c : Constants) (I : Band) (hb : 0 < B)
    (hF : smoothList F (Ioo 0 B)) (hs : Function.support F ⊆ ↑s) :
    let u := stationFlatSum c I s F
    Amplitude u ∧ Amplitude (toEnergy c u) ∧ normAmp u = halfNorm F ∧
      normAmp (toEnergy c u)^2 = c.hbar/2 * (energyForm false B F).toReal := by
  intro u
  have hd (j : ModeIndex) (_ : j ∈ s) := (flatCore_data hF j).1
  have hc (j : ModeIndex) (_ : j ∈ s) := (flatCore_data hF j).2.1
  have hp (j : ModeIndex) (_ : j ∈ s) : tsupport (F j) ⊆ Ioi 0 :=
    (flatCore_data hF j).2.2.trans Ioo_subset_Ioi_self
  refine ⟨stationFlatSum_amplitude c I s F,stationFlatSum_energy_amplitude c I s hd hc hp,?_,?_⟩
  · have he : normAmp u ^ 2 = halfNorm F ^ 2 :=
      (stationFlatSum_norm c I s hd hc).trans (stationFlat_halfNorm_sq hF s hs).symm
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp he
  · rw [stationFlat_energyForm_toReal hb hF s hs]
    exact stationFlatSum_energy c I s hd hc hp

private theorem flatCore_extend (c : Constants) (I : Band)
    (hs : Function.support F ⊆ ↑s) (hst : s ⊆ t) :
    stationFlatSum c I t F =ᵐ[volume] stationFlatSum c I s F := by
  have h0 (j : ModeIndex) : Real.sqrt c.hbar • modeAmp c I j 0 =ᵐ[volume] (0 : Amp) := by
    simpa only [stationFlatSum, Finset.sum_singleton,Pi.zero_apply] using
      stationFlatSum_zero_ae c I {j}
  filter_upwards [(t.eventually_all).mpr (fun j _ => h0 j)] with k hk
  simp only [stationFlatSum,Finset.smul_sum,Finset.sum_apply]
  symm
  refine Finset.sum_subset hst fun j hj hjs => ?_
  rw [Function.notMem_support.mp (fun h => hjs (hs h))]
  exact hk j hj

/-- Interpreting two finite lists on the union of their supports gives the exact
two distances, also when their angular cutoffs differ. -/
theorem stationFlat_core_dist (c : Constants) (I : Band) (hb : 0 < B)
    (hF : smoothList F (Ioo 0 B)) (hs : Function.support F ⊆ ↑s)
    (hG : smoothList G (Ioo 0 B)) (ht : Function.support G ⊆ ↑t) :
    let u := stationFlatSum c I s F
    let v := stationFlatSum c I t G
    dist (ampLp u) (ampLp v) = halfNorm (F-G) ∧
    dist (ampLp (toEnergy c u)) (ampLp (toEnergy c v)) ^ 2 =
      c.hbar/2 * (energyForm false B (F-G)).toReal := by
  intro u v
  have hs' : s ⊆ s ∪ t := Finset.subset_union_left
  have ht' : t ⊆ s ∪ t := Finset.subset_union_right
  have hFG : Function.support (F-G) ⊆ ↑(s ∪ t) := by
    intro j hj
    by_contra h
    have h₁ : F j = 0 := Function.notMem_support.mp fun he => h (hs' (hs he))
    have h₂ : G j = 0 := Function.notMem_support.mp fun he => h (ht' (ht he))
    exact hj (by simp only [Pi.sub_apply,h₁,h₂,sub_zero])
  have he : stationFlatSum c I (s ∪ t) (F-G) =ᵐ[volume] u-v :=
    (stationFlatSum_sub c I (s ∪ t) (fun j _ => (flatCore_data hF j).1)
      (fun j _ => (flatCore_data hF j).2.1) (fun j _ => (flatCore_data hG j).1)
      (fun j _ => (flatCore_data hG j).2.1)).trans
      ((flatCore_extend c I hs hs').sub (flatCore_extend c I ht ht'))
  have he' : toEnergy c (stationFlatSum c I (s ∪ t) (F-G)) =ᵐ[volume]
      toEnergy c u - toEnergy c v := by
    filter_upwards [he] with k hk
    simp only [toEnergy,weightedAmp,hk,Pi.sub_apply,smul_sub]
  obtain ⟨hu,hu',_⟩ := stationFlat_core c I hb hF hs
  obtain ⟨hv,hv',_⟩ := stationFlat_core c I hb hG ht
  obtain ⟨_,_,hN,hE⟩ := stationFlat_core c I hb (smoothList_sub hF hG) hFG
  rw [dist_eq_norm,← ampLp_sub hu hv,ampLp_norm (amplitude_sub hu hv),← norm_congr he,
    dist_eq_norm,← ampLp_sub hu' hv',ampLp_norm (amplitude_sub hu' hv'),← norm_congr he']
  exact ⟨hN,hE⟩

end QG.Scalar.Measurements.Stations
