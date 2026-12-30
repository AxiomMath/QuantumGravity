import QG.Scalar.Measurements.Stations.Rays.StationRayMode
import QG.Scalar.BlackHoles.Evaporation.Observations.EarMoments

/-! Simultaneous line packets on a finite list of distinct angular rows. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Interval Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone

open private ampLp_finset_sum from QG.Scalar.BlackHoles.Evaporation.Observations.EarMoments
open private stationFlatSum_normOrthogonal from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatSum

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000


variable {ι : Type} [Fintype ι] {J : ι → ModeIndex} {f g : ι → ℝ → ℝ}

private theorem raySum_weight (u : ι → Amp) (w : Space3 → ℝ) :
    weightedAmp (∑ i, u i) w = ∑ i, weightedAmp (u i) w := by
  funext k
  simp only [weightedAmp,Finset.sum_apply,Finset.smul_sum]

private theorem raySum_norm (hJ : Function.Injective J) (u : ι → Amp)
    (h : ∀ i, Amplitude (u i)) (ho : ∀ i j, i ≠ j → pairAmp (u i) (u j) = 0) :
    Amplitude (∑ i, u i) ∧ normAmp (∑ i, u i)^2 = ∑ i, normAmp (u i)^2 := by
  classical
  refine ⟨(ampLp_finset_sum _ _ fun i _ => h i).1,?_⟩
  let s := Finset.univ.map ⟨J,hJ⟩
  let v := Function.extend J u 0
  have hv (i : ι) : v (J i) = u i := hJ.extend_apply u 0 i
  have eq (F : Amp → ℝ) : (∑ j ∈ s, F (v j)) = ∑ i, F (u i) := by simp [s,hv]
  have e : (∑ j ∈ s, v j) = ∑ i, u i := by simp [s,hv]
  rw [← e,← eq (fun y => normAmp y ^ 2)]
  apply stationFlatSum_normOrthogonal
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    simpa only [Function.Embedding.coeFn_mk,hv] using h i
  · intro j hj k hk hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hk
    simpa only [Function.Embedding.coeFn_mk,hv] using ho i l (fun he => hne (congrArg J he))

theorem stationRaySum_weights (c : Constants) (I : Band) (hJ : Function.Injective J)
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) :
    let u := ∑ i, stationRayMode c I (J i) (f i)
    Amplitude u ∧ Amplitude (toEnergy c u) ∧ Amplitude (toAmp c u) ∧
      normAmp (toEnergy c u)^2 = c.hbar / 2 * ∑ i, ∫ x, (deriv (f i) x)^2 ∧
      normAmp (toAmp c u)^2 = 2 / c.hbar * ∑ i, ∫ x, (f i x)^2 := by
  let v (i : ι) := stationRayMode c I (J i) (f i)
  have hp (i : ι) := stationRayMode_energy c I (J i) (hf i).1 (hf i).2
  have hn (i : ι) := stationRayMode_inverse c I (J i) (hf i).1 (hf i).2
  have ortho (i j : ι) (h : i ≠ j) := stationRayMode_orthogonal c I (hJ.ne h)
    (hf i).1 (hf i).2 (hf j).1 (hf j).2
  have hi := raySum_norm hJ (fun i => toEnergy c (v i)) (fun i => (hp i).1)
    (fun i j h => (ortho i j h).1)
  have lo := raySum_norm hJ (fun i => toAmp c (v i)) (fun i => (hn i).1)
    (fun i j h => (ortho i j h).2)
  intro u
  have e : toEnergy c u = ∑ i, toEnergy c (v i) := raySum_weight _ _
  have a : toAmp c u = ∑ i, toAmp c (v i) := raySum_weight _ _
  rw [e,a,hi.2,lo.2,Finset.mul_sum,Finset.mul_sum]
  exact ⟨(ampLp_finset_sum _ v fun _ _ => stationRayMode_valid ..).1,hi.1,lo.1,
    Finset.sum_congr rfl (fun i _ => (hp i).2),Finset.sum_congr rfl (fun i _ => (hn i).2)⟩

theorem stationRaySum_read (c : Constants) (I : Band) (J : ι → ModeIndex)
    (f : ι → ℝ → ℝ) {z : Amp} (hz : Amplitude z) :
    (pairAmp z (∑ i, stationRayMode c I (J i) (f i))).im =
      ∑ i, (pairAmp z (stationRayMode c I (J i) (f i))).im := by
  obtain ⟨h,e⟩ := ampLp_finset_sum Finset.univ (fun i => stationRayMode c I (J i) (f i))
    (fun _ _ => stationRayMode_valid ..)
  rw [← ampLp_inner hz h,e,inner_sum,Complex.im_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg Complex.im (ampLp_inner hz (stationRayMode_valid ..))

theorem stationRaySum_pair (c : Constants) (I : Band) (hJ : Function.Injective J)
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i)) :
    (pairAmp (∑ i, stationRayMode c I (J i) (f i)) (∑ i, stationRayMode c I (J i) (g i))).im =
      ∑ i, ∫ x, deriv (f i) x * g i x := by
  classical
  obtain ⟨h,e⟩ := ampLp_finset_sum Finset.univ (fun i => stationRayMode c I (J i) (f i))
    (fun _ _ => stationRayMode_valid ..)
  rw [stationRaySum_read c I J _ h]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ampLp_inner h (stationRayMode_valid ..),e,sum_inner,Complex.im_sum,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [ampLp_inner (stationRayMode_valid ..) (stationRayMode_valid ..)]
    exact (stationRayMode_pair c I (J i) (J i) (hf i).1 (hf i).2
      (hg i).1 (hg i).2).trans (ite_eq_left rfl)
  · intro j _ hji
    rw [ampLp_inner (stationRayMode_valid ..) (stationRayMode_valid ..),
      stationRayMode_pair c I (J j) (J i) (hf j).1 (hf j).2 (hg i).1 (hg i).2,
      ite_eq_right (hJ.ne hji)]

end QG.Scalar.Measurements.Stations
