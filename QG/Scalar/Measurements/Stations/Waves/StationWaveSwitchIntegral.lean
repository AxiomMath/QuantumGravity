import QG.Scalar.Measurements.Stations.Waves.StationWaveSwitch
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Integrated switch estimates from bounds on finite mode sums. -/

open Set MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A bound on every finite sum of path energies on the strip controls the
sum of the integrated switch energies with the same weights. -/
theorem stationWaveSwitch_integral {d : ℕ} {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    ∃ C > (0:ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {ι : Type*} {I : Set ℝ}, IsOpen I → tsupport w ⊆ I →
      ∀ (U : ι → ℕ → ℝ → E) (a : ι → ℝ), (∀ m, 0 ≤ a m) →
      (∀ m, ∀ j ≤ d+1, ContinuousOn (U m j) I) →
      (∀ m, ∀ j < d+1, ∀ t ∈ I, HasDerivAt (U m j) (U m (j+1) t) t) →
      ∀ j ≤ d, ∀ M : ℝ, 0 ≤ M →
      (∀ t ∈ I, ∀ S : Finset ι, (∑ m ∈ S, a m * ∑ i ∈ Finset.range (j+2), ‖U m i t‖^2) ≤ M) →
      let B := fun m => a m * ∫ t : ℝ, ‖iteratedDeriv j (stationWaveSwitch w (U m)) t‖^2
      Summable B ∧ (∑' m, B m) ≤ C * M := by
  obtain ⟨K,hK,hswitch⟩ := stationWaveSwitch_bounds (d := d) hw hc
  let T := tsupport w
  let μ := (volume : Measure ℝ).restrict T
  let L := (volume : Measure ℝ).real T
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let : IsFiniteMeasure μ := ⟨by
    change (volume : Measure ℝ).restrict T univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (show IsCompact T from hc).measure_lt_top⟩
  refine ⟨(1+L)*K, by positivity, ?_⟩
  intro E _ _ ι I ho hs U a ha hu hd j hj M hM hEnergy
  let F (m : ι) (t : ℝ) := a m * ‖iteratedDeriv j (stationWaveSwitch w (U m)) t‖^2
  let B (m : ι) := a m * ∫ t : ℝ, ‖iteratedDeriv j (stationWaveSwitch w (U m)) t‖^2
  change Summable B ∧ (∑' m, B m) ≤ (1+L)*K*M
  have hSwitch (m : ι) := hswitch ho hs (U m) (hu m) (hd m)
  have hFcont (m : ι) : Continuous (F m) :=
    continuous_const.mul (((hSwitch m).1.continuous_iteratedDeriv j (by exact_mod_cast hj)).norm.pow 2)
  have hFnonneg (m : ι) (t : ℝ) : 0 ≤ F m t := mul_nonneg (ha m) (sq_nonneg _)
  have hPoint (t : ℝ) (ht : t ∈ T) (S : Finset ι) : ∑ m ∈ S, F m t ≤ K*M := by
    calc
      _ ≤ ∑ m ∈ S, a m * (K * ∑ i ∈ Finset.range (j+2), ‖U m i t‖^2) :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (((hSwitch m).2 j hj).2 t) (ha m)
      _ = K * (∑ m ∈ S, a m * ∑ i ∈ Finset.range (j+2), ‖U m i t‖^2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ K*M := mul_le_mul_of_nonneg_left (hEnergy t (hs ht) S) hK.le
  have hAE : ∀ᵐ t ∂μ, t ∈ T := ae_restrict_mem (isClosed_tsupport w).measurableSet
  have hInt (m : ι) : Integrable (F m) μ :=
    Integrable.of_bound (hFcont m).aestronglyMeasurable (K*M) (hAE.mono fun t ht => by
      simpa only [Finset.sum_singleton, Real.norm_of_nonneg (hFnonneg m t)] using hPoint t ht {m})
  have hB (m : ι) : B m = ∫ t, F m t ∂μ := by
    change a m * (∫ t : ℝ, ‖iteratedDeriv j (stationWaveSwitch w (U m)) t‖^2) = ∫ t in T, F m t
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact (integral_const_mul _ _).symm
    · intro t ht
      have hzero := image_eq_zero_of_notMem_tsupport (fun hp => ht (((hSwitch m).2 j hj).1 hp))
      simp [F, hzero]
  have hBnonneg : 0 ≤ B := fun m => by
    rw [hB m]
    exact integral_nonneg (hFnonneg m)
  have hFinite (S : Finset ι) : ∑ m ∈ S, B m ≤ (1+L)*K*M := by
    calc
      _ = ∫ t, ∑ m ∈ S, F m t ∂μ := by
        rw [integral_finsetSum S (fun m _ => hInt m)]
        exact Finset.sum_congr rfl fun m _ => hB m
      _ ≤ ∫ _ : ℝ, K*M ∂μ :=
        integral_mono_ae (integrable_finsetSum S fun m _ => hInt m) (integrable_const _)
          (hAE.mono fun t ht => hPoint t ht S)
      _ = L * (K*M) := by
        change (∫ _ in T, K*M) = L * (K*M)
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ (1+L)*K*M := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hK.le hM)
  have hSummable := summable_of_sum_le hBnonneg hFinite
  exact ⟨hSummable, hSummable.tsum_le_of_sum_le hFinite⟩


end QG.Scalar.Measurements.Stations
