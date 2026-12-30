import QG.Scalar.Measurements.Stations.Waves.StationWaveOffTime
import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedPair

/-! Sum the single-harmonic pairing estimates and pass to arbitrary radial data. -/

open MeasureTheory Set QG.ScalarModel.Null
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The time frequencies attached to one harmonic in the list. -/
noncomputable def stationWaveFrequencies (S : Finset (ModeIndex × ℤ)) (m : ModeIndex) :
    Finset ℤ := (S.filter fun i => i.1 = m).image Prod.snd

/-- The signed finite-list comparison follows from the advanced pairing
estimate on each harmonic for data in a dense radial core. -/
theorem stationWaveSignedLists {a l B : ℝ} (ha : a < l) (hB : 0 < B)
    {K : StationWaveColumns} {D : Set (Lp ℂ 2 (volume : Measure ℝ))} (hd : Dense D)
    (h : ∀ S : Finset (ModeIndex × ℤ), (∀ i ∈ S, i.2 < 0) →
      ∀ x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ), (∀ i, x i ∈ D) →
        let F := fun m => stationWavePolynomial (l-a) (stationWaveFrequencies S m)
          (fun n => x (m,n))
        ∃ Z : ModeIndex → ℝ → Lp ℂ 2 (volume : Measure ℝ),
          (∀ m ∈ S.image Prod.fst, ContinuousOn (Z m) (Icc a l) ∧
            (1+(m.degree:ℝ))^2 * (∫ s in a..l, ‖Z m s‖^2) ≤
              B^2 * ∫ s in a..l, ‖F m s‖^2) ∧
          ‖∑ i ∈ S, K i (x i)‖^2 - ‖∑ i ∈ S, K (i.1,-i.2) (stationWaveConj (x i))‖^2 =
            2 * ∑ m ∈ S.image Prod.fst, ∫ s in a..l, (⟪Z m s,F m s⟫_ℂ).im) :
    StationWaveSigned (2*B) K := by
  intro S hS x
  let direct (u : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ)) :=
    ‖∑ i ∈ S, K i (u i)‖^2
  let reflected (u : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ)) :=
    ‖∑ i ∈ S, K (i.1,-i.2) (stationWaveConj (u i))‖^2
  have hDense : Dense (univ.pi fun _ : ModeIndex × ℤ => D) :=
    dense_pi univ fun _ _ => hd
  have hClosed : IsClosed {u | direct u ≤ reflected u + (2*B) * ∑ i ∈ S, stationWaveCost u i} := by
    have hDirect : Continuous direct :=
      (continuous_finsetSum S fun i _ => (K i).continuous.comp (continuous_apply i)).norm.pow 2
    have hReflected : Continuous reflected :=
      (continuous_finsetSum S fun i _ => (K (i.1,-i.2)).continuous.comp
        (stationWaveConj.continuous.comp (continuous_apply i))).norm.pow 2
    have hCost : Continuous (fun u => ∑ i ∈ S, stationWaveCost u i) :=
      continuous_finsetSum S fun i _ => ((continuous_apply i).norm.pow 2).div_const _
    exact isClosed_le hDirect (hReflected.add (continuous_const.mul hCost))
  change x ∈ {u | direct u ≤ reflected u + (2*B) * ∑ i ∈ S, stationWaveCost u i}
  apply hClosed.closure_subset_iff.2 _ (hDense x)
  intro u hu
  obtain ⟨Z,hZ,hPair⟩ := h S hS u (fun i => hu i (mem_univ i))
  let F (m : ModeIndex) := stationWavePolynomial (l-a) (stationWaveFrequencies S m)
    (fun n => u (m,n))
  let q (m : ModeIndex) := ∫ s in a..l, (⟪Z m s,F m s⟫_ℂ).im
  have hFlat :
      (∑ m ∈ S.image Prod.fst, ∑ n ∈ stationWaveFrequencies S m, stationWaveCost u (m,n)) =
        ∑ i ∈ S, stationWaveCost u i := by
    have hMap : ∀ i ∈ S, Prod.fst i ∈ S.image Prod.fst := fun i hi => Finset.mem_image_of_mem _ hi
    rw [← Finset.sum_fiberwise_of_maps_to hMap (stationWaveCost u)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hInj : Set.InjOn (Prod.snd : ModeIndex × ℤ → ℤ) ↑(S.filter fun i => i.1 = m) := by
      intro i hi j hj hij
      exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hij
    rw [stationWaveFrequencies, Finset.sum_image hInj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (Finset.mem_filter.mp hi).2]
  have hBound : (∑ m ∈ S.image Prod.fst, q m) ≤ B * ∑ i ∈ S, stationWaveCost u i := by
    rw [← hFlat, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    exact (le_abs_self (q m)).trans (stationWaveAdvancedPair ha hB (d := 1+(m.degree:ℝ))
      (by positivity) (stationWaveFrequencies S m) (fun n => u (m,n)) (Z m)
        (hZ m hm).1 (hZ m hm).2)
  have hPair' : direct u - reflected u = 2 * ∑ m ∈ S.image Prod.fst, q m := hPair
  have hScaled := mul_le_mul_of_nonneg_left hBound (by norm_num : (0:ℝ) ≤ 2)
  change direct u ≤ reflected u + (2*B) * ∑ i ∈ S, stationWaveCost u i
  nlinarith only [hPair', hScaled]

end QG.Scalar.Measurements.Stations
