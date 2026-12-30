import QG.Scalar.Fields.Reconstruction.WaveCutComparison
import QG.Scalar.Fields.Reconstruction.WaveFourierTail

/-! A uniform bound on the cut coordinate derivatives controls the
ordinary L² tail, with the same Fourier normalization. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

private abbrev F := Lp.fourierTransformₗᵢ Space3 ℂ

theorem spatialWaveCutoff_sub_le_derivatives {n m : ℕ} (hnm : n ≤ m) (v : WaveFourierL2) :
    (2 * Real.pi * n) ^ 2 * ‖spatialWaveCutoff m v - spatialWaveCutoff n v‖ ^ 2 ≤
      ∑ j, ‖spatialWaveCutDerivative m j v‖ ^ 2 := by
  let w := spatialWaveCutoff m v - spatialWaveCutoff n v
  let C : ℝ := (2 * Real.pi * n) ^ 2
  let f (j : Axis) := F (spatialWaveCutDerivative m j v)
  have hI (z : WaveFourierL2) : Integrable (fun k => ‖z k‖ ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable z).norm).mp (Lp.memLp z).norm
  have hsum (k : Space3) :
      (∑ j : Axis, ‖((2 * Real.pi * k j : ℝ) : ℂ) * Complex.I * F v k‖ ^ 2) =
        (2 * Real.pi) ^ 2 * ‖k‖ ^ 2 * ‖F v k‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_pow, one_mul,
      Real.norm_eq_abs, sq_abs, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← EuclideanSpace.real_norm_sq_eq k]
  have hpoint : ∀ᵐ k ∂volume, C * ‖F w k‖ ^ 2 ≤ ∑ j, ‖f j k‖ ^ 2 := by
    have hw : ⇑(F w) =ᵐ[volume] fun k => F (spatialWaveCutoff m v) k - F (spatialWaveCutoff n v) k := by
      rw [show F w = F (spatialWaveCutoff m v) - F (spatialWaveCutoff n v) by simp [w]]
      exact Lp.coeFn_sub _ _
    filter_upwards [hw, spatialWaveCutoff_fourier_ae m v, spatialWaveCutoff_fourier_ae n v,
      ae_all_iff.mpr fun j => spatialWaveCutDerivative_fourier_ae m j v] with k hw hm hn hd
    change F w k = _ at hw
    change F (spatialWaveCutoff m v) k = _ at hm
    change F (spatialWaveCutoff n v) k = _ at hn
    have hb : Metric.ball (0 : Space3) (n : ℝ) ⊆ Metric.ball (0 : Space3) (m : ℝ) :=
      Metric.ball_subset_ball (by exact_mod_cast hnm)
    rw [hw, hm, hn]
    by_cases hkn : k ∈ Metric.ball (0 : Space3) (n : ℝ)
    · simp [hkn, hb hkn, Finset.sum_nonneg]
    · by_cases hkm : k ∈ Metric.ball (0 : Space3) (m : ℝ)
      · have hnk : (n : ℝ) ≤ ‖k‖ := le_of_not_gt fun h => hkn (mem_ball_zero_iff.mpr h)
        have hdf (j : Axis) : f j k = ((2 * Real.pi * k j : ℝ) : ℂ) * Complex.I * F v k := by
          exact (hd j).trans (by simp [waveCutSpectrum, hkm])
        simp only [indicator_of_mem hkm, indicator_of_notMem hkn, sub_zero, hdf, hsum, C, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnk 2) (by positivity))
          (sq_nonneg _)
      · simp [hkn, hkm, Finset.sum_nonneg]
  change C * ‖w‖ ^ 2 ≤ ∑ j, ‖spatialWaveCutDerivative m j v‖ ^ 2
  rw [← F.norm_map w, waveL2_norm_sq, ← integral_const_mul]
  have hd (j : Axis) : ‖spatialWaveCutDerivative m j v‖ ^ 2 = ∫ k, ‖f j k‖ ^ 2 := by
    rw [← F.norm_map (spatialWaveCutDerivative m j v), waveL2_norm_sq]
  simp_rw [hd]
  rw [← integral_finsetSum _ (fun j _ => hI (f j))]
  exact integral_mono_ae ((hI (F w)).const_mul C)
    (integrable_finsetSum _ fun j _ => hI (f j)) hpoint

/-- The estimates for larger projected derivatives pass to the full
discarded tail by strong convergence of the Fourier projections. -/
theorem spatialWaveCutoff_tail_le_derivatives (n : ℕ) (v : WaveFourierL2) {C : ℝ}
    (h : ∀ m ≥ n, ∑ j, ‖spatialWaveCutDerivative m j v‖ ^ 2 ≤ C) :
    (2 * Real.pi * n) ^ 2 * ‖v - spatialWaveCutoff n v‖ ^ 2 ≤ C := by
  have hl : Tendsto (fun m => ‖spatialWaveCutoff m v - spatialWaveCutoff n v‖ ^ 2)
      atTop (𝓝 (‖v - spatialWaveCutoff n v‖ ^ 2)) :=
    ((spatialWaveCutoff_tendsto v).sub tendsto_const_nhds).norm.pow 2
  have ht : Tendsto (fun m => (2 * Real.pi * n) ^ 2 *
      ‖spatialWaveCutoff m v - spatialWaveCutoff n v‖ ^ 2)
      atTop (𝓝 ((2 * Real.pi * n) ^ 2 * ‖v - spatialWaveCutoff n v‖ ^ 2)) :=
    tendsto_const_nhds.mul hl
  exact le_of_tendsto ht ((eventually_ge_atTop n).mono fun m hm =>
    (spatialWaveCutoff_sub_le_derivatives hm v).trans (h m hm))

end QG.Scalar.Fields
