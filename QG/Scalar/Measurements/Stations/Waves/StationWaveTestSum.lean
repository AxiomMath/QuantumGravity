import QG.Scalar.Measurements.Stations.Waves.StationWaveTestDecay
import Mathlib.Analysis.PSeries

/-! Absolute and polynomially weighted summability of the time-test coefficients. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveTestSum {l : ℝ} (hl : 0 < l) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {K : Set ℝ}, K ⊆ Ioo 0 l →
    ∀ {φ : ℝ → ℝ}, StationWaveTimeTest l K 1 1 (n+2) φ →
      let a := fun j : ℤ => ‖fourierCoeffOn hl (fun t => (φ t : ℂ)) j‖
      Summable a ∧ Summable (fun j : ℤ => (1+|(j:ℝ)|)^n * a j) ∧
      (∑' j : ℤ, (1+|(j:ℝ)|)^n * a j) ≤ C := by
  let g (j : ℤ) : ℝ := if j = 0 then 1 else 1 / (j : ℝ)^2
  have hg : ∀ j, 0 ≤ g j := by
    intro j
    unfold g
    split <;> positivity
  have hgSum : Summable g := by
    have h := (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).add
      (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
    apply h.congr
    intro j
    by_cases hj : j = 0 <;> simp [g, hj]
  have hgCompare (j : ℤ) : 1 / (1+|(j:ℝ)|)^2 ≤ g j := by
    by_cases hj : j = 0
    · simp [g, hj]
    · simp only [g, ite_eq_right hj, ← sq_abs (j : ℝ)]
      have hjCast : (j : ℝ) ≠ 0 := by exact_mod_cast hj
      apply one_div_le_one_div_of_le (sq_pos_of_ne_zero (abs_ne_zero.mpr hjCast))
      exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  obtain ⟨B, hB, hDecay⟩ := stationWaveTestDecay hl (n+2)
  refine ⟨B * ∑' j, g j, mul_nonneg hB (tsum_nonneg hg), ?_⟩
  intro K hK φ hφ a
  let w (j : ℤ) : ℝ := (1+|(j:ℝ)|)^n * a j
  change Summable a ∧ Summable w ∧ (∑' j, w j) ≤ _
  have ha (j : ℤ) : 0 ≤ a j := norm_nonneg _
  have hw (j : ℤ) : w j ≤ B * g j := calc
    _ ≤ B / (1+|(j:ℝ)|)^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      unfold w
      rw [mul_right_comm, ← pow_add]
      exact hDecay hK hφ j
    _ = B * (1 / (1+|(j:ℝ)|)^2) := by rw [mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hgCompare j) hB
  have hBSum := hgSum.mul_left B
  have hwSum : Summable w :=
    hBSum.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (ha j)) hw
  have haSum : Summable a := hwSum.of_nonneg_of_le ha fun j =>
    le_mul_of_one_le_left (ha j) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
  exact ⟨haSum, hwSum, (hwSum.tsum_le_tsum hw hBSum).trans_eq tsum_mul_left⟩

theorem stationWaveFixedSum {p : ℕ} {a v : ℤ → ℂ} {k : ℤ} {x : ℂ}
    {C M : ℝ} (hM : 0 ≤ M)
    (sum : HasSum (fun j => a j * v (k+j)) x)
    (h : Summable (fun j : ℤ => (1+|(j:ℝ)|)^p * ‖a j‖))
    (price : (∑' j : ℤ, (1+|(j:ℝ)|)^p * ‖a j‖) ≤ C)
    (bound : ∀ j : ℤ, ‖v (k+j)‖ ≤ M*(1+|(j:ℝ)|)^p) :
    ‖x‖ ≤ M*C := by
  refine le_of_tendsto' sum.norm fun T => ?_
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ T, M * ((1+|(j:ℝ)|)^p * ‖a j‖) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul,← mul_assoc,mul_comm _ ‖a j‖]
      exact mul_le_mul_of_nonneg_left (bound j) (norm_nonneg _)
    _ ≤ M*C := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((h.sum_le_tsum T (fun _ _ => by positivity)).trans price) hM

end QG.Scalar.Measurements.Stations
