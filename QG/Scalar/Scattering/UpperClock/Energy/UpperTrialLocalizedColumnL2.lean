import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedWave
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Bounded and square-integrable columns for the screened localization. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson.TensorTests
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private plane tensorCoeff kronecker momentumSquare momentumSquare_ne from QG.Boson.TensorTests.Screen

private theorem trial_plane_abs_le (k : Space3) (i j : Axis) : |plane k i j| ≤ 2 := by
  have hδ : |kronecker i j| ≤ 1 := by
    unfold kronecker
    split_ifs <;> norm_num
  have hs (a : Axis) : (k a)^2 ≤ momentumSquare k :=
    Finset.single_le_sum (fun x _ => sq_nonneg (k x)) (Finset.mem_univ a)
  have hm : |k j * k i| ≤ momentumSquare k := by
    rw [abs_mul]
    nlinarith [hs i, hs j, sq_nonneg (|k j| - |k i|), sq_abs (k i), sq_abs (k j)]
  have hC : |k j * (k i / momentumSquare k)| ≤ 1 := by
    by_cases hk : k = 0
    · simp [hk]
    · have hp : 0 < momentumSquare k := lt_of_le_of_ne
        (Finset.sum_nonneg fun a _ => sq_nonneg (k a)) (momentumSquare_ne hk).symm
      rw [← mul_div_assoc, abs_div, abs_of_pos hp]
      exact (div_le_iff₀ hp).mpr (by simpa only [one_mul] using hm)
  exact (abs_sub _ _).trans (by linarith)

theorem trial_screenCoordinate_norm_le (d a : Component) (k : Space3) :
    ‖screenCoordinate d k a‖ ≤ 6 := by
  rcases d with ⟨i,j⟩ | d <;> rcases a with ⟨u,v⟩ | a
  · by_cases h : k = 0
    · simp [screenCoordinate, h]
    rw [screenCoordinate, ite_eq_right h, Complex.norm_real, Real.norm_eq_abs, tensorCoeff]
    let x := plane k i u * plane k j v
    let y := plane k j u * plane k i v
    let z := plane k i j * plane k u v
    have hm (i j u v : Axis) : |plane k i j * plane k u v| ≤ 4 := by
      rw [abs_mul]
      exact (mul_le_mul (trial_plane_abs_le k i j) (trial_plane_abs_le k u v)
        (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    calc
      |(x+y-z)/2| = |x+y-z| / 2 := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (|x|+|y|+|z|)/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ 6 := by linarith [hm i u j v, hm j u i v, hm i j u v]
  all_goals norm_num [screenCoordinate]

/-- Pointwise bound for the localized column with the actual screen
coordinates and tapers between zero and one. -/
theorem trialLocalizedColumn_norm_le (g : Space3 → ℝ) {θ θ' : Space3 → ℝ}
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ p, θ' p ∈ Icc 0 1)
    (d a : Component) (p k : Space3) :
    ‖trialLocalizedColumn g θ θ' a d p k‖ ≤
      6 * trialFourierScale^2 * (∫ y, ‖g y‖) := by
  let C := trialFourierScale^2 * (∫ y, ‖g y‖)
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  have hp : ‖(θ' p : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg (hθ' p).1] using (hθ' p).2
  have hk : ‖(θ k : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg (hθ k).1] using (hθ k).2
  simp only [trialLocalizedColumn, norm_mul]
  calc
    _ ≤ (1*6)*(C*1) := mul_le_mul
      (mul_le_mul hp (trial_screenCoordinate_norm_le d a p) (norm_nonneg _) zero_le_one)
      (mul_le_mul (trialWindowKernel_norm_le g 0 p k) hk (norm_nonneg _) hC)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = _ := by dsimp [C]; ring

/-- For each input momentum and spin, the annular localization
produces square-integrable output components. -/
theorem trialLocalizedColumn_memLp {g θ θ' : Space3 → ℝ}
    (hg : Measurable g) (hmθ : Measurable θ) (hmθ' : Measurable θ')
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ p, θ' p ∈ Icc 0 1)
    (hS : HasCompactSupport θ') (d a : Component) (k : Space3) :
    MemLp (fun p => trialLocalizedColumn g θ θ' a d p k) 2 volume := by
  have hm := (trialLocalizedColumn_measurable hg hmθ hmθ' a d).comp
    (measurable_id.prodMk (measurable_const (a := k)))
  have hSP : HasCompactSupport (fun p => trialLocalizedColumn g θ θ' a d p k) :=
    HasCompactSupport.of_support_subset_isCompact hS fun p hp =>
      subset_tsupport θ' (fun hz => hp (trialLocalizedColumn_output_support g θ θ' a d hz))
  exact hSP.memLp_of_bound hm.aestronglyMeasurable _
    (Eventually.of_forall fun p => trialLocalizedColumn_norm_le g hθ hθ' d a p k)

end QG.Scalar.Scattering
