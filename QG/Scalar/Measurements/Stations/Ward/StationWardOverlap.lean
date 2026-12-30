import QG.Boson.RealFrame.Space

/-! Finite overlap of geometric bands in the real frame ambient space. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Boson
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationWardOverlap_normSq (f : RealFrameAmbient) :
    ‖f‖^2 = ∫ p : Space3, ‖f p‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (.of_forall fun p => (norm_sq_eq_re_inner (𝕜 := ℂ) (f p)).symm)

private theorem stationWardOverlap_card {R x : ℝ} (hR : 1 < R) (A : Finset ℕ)
    (hA : ∀ n ∈ A, x ∈ Ico (R^n/R) (R^2*R^n)) : A.card ≤ 3 := by
  by_cases h : A.Nonempty
  · let m := A.min' h
    have hm := hA m (Finset.min'_mem A h)
    have hSub : A ⊆ Finset.Ico m (m+3) := by
      intro n hn
      refine Finset.mem_Ico.mpr ⟨Finset.min'_le A n hn, ?_⟩
      by_contra! hGap
      have hPow : R^(m+3) ≤ R^n := pow_le_pow_right₀ hR.le hGap
      have hBand : R^2 * R^m ≤ R^n / R := by
        apply (le_div_iff₀ (zero_lt_one.trans hR)).mpr
        calc
          R^2 * R^m * R = R^(m+3) := by rw [pow_add]; ring
          _ ≤ R^n := hPow
      exact (not_lt_of_ge (hBand.trans (hA n hn).1)) hm.2
    exact (Finset.card_le_card hSub).trans (by simp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem stationWardOverlap {R : ℝ} (hR : 1 < R) (S : Finset ℕ)
    (F : ℕ → RealFrameAmbient)
    (active : ∀ n ∈ S, ∀ᵐ p ∂(volume : Measure Space3), F n p ≠ 0 →
      1+‖p‖ ∈ Ico (R^n/R) (R^2*R^n)) :
    ‖∑ n ∈ S, F n‖^2 ≤ 3 * ∑ n ∈ S, ‖F n‖^2 := by
  classical
  have hInt (n : ℕ) : Integrable (fun p : Space3 => ‖F n p‖^2) volume :=
    (Lp.memLp (F n)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hActive : ∀ᵐ p ∂(volume : Measure Space3), ∀ n ∈ S, F n p ≠ 0 →
      1+‖p‖ ∈ Ico (R^n/R) (R^2*R^n) :=
    (ae_ball_iff S.finite_toSet.countable).mpr active
  have hPoint : ∀ᵐ p ∂(volume : Measure Space3),
      ‖(∑ n ∈ S, F n) p‖^2 ≤ 3 * ∑ n ∈ S, ‖F n p‖^2 := by
    filter_upwards [hActive, Lp.coeFn_fun_finsetSum S F] with p hp hSum
    rw [hSum]
    let A := S.filter (fun n => F n p ≠ 0)
    have hSub : A ⊆ S := Finset.filter_subset _ _
    have hCard : (A.card : ℝ) ≤ 3 := by
      exact_mod_cast stationWardOverlap_card hR A (fun n hn =>
        hp n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2)
    have hRestrict : (∑ n ∈ A, F n p) = ∑ n ∈ S, F n p := by
      refine Finset.sum_subset hSub fun n hn hnA => ?_
      by_contra hp'
      exact hnA (Finset.mem_filter.mpr ⟨hn, hp'⟩)
    rw [← hRestrict]
    calc
      ‖∑ n ∈ A, F n p‖^2 ≤ (∑ n ∈ A, ‖F n p‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (A.card : ℝ) * ∑ n ∈ A, ‖F n p‖^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ 3 * ∑ n ∈ A, ‖F n p‖^2 :=
        mul_le_mul_of_nonneg_right hCard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ 3 * ∑ n ∈ S, ‖F n p‖^2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hSub fun n _ _ => sq_nonneg ‖F n p‖) (by norm_num)
  rw [stationWardOverlap_normSq]
  calc
    _ ≤ ∫ p : Space3, 3 * ∑ n ∈ S, ‖F n p‖^2 :=
      integral_mono_ae
        ((Lp.memLp (∑ n ∈ S, F n)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
        ((integrable_finsetSum S (fun n _ => hInt n)).const_mul 3) hPoint
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum S (fun n _ => hInt n)]
      simp only [stationWardOverlap_normSq]

end QG.Scalar.Measurements.Stations
