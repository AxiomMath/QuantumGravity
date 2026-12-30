import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! The discrete log-convexity step in the tame derivative estimate.
It allows zero derivative norms and uneven constants in the recurrence. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem discrete_chord (B : ℕ → ℝ) (m : ℕ)
    (h : ∀ n, n + 2 ≤ m → B (n+1) - B n ≤ B (n+2) - B (n+1)) :
    ∀ j ≤ m, (m : ℝ) * (B j - B 0) ≤ (j : ℝ) * (B m - B 0) := by
  have hedge (n : ℕ) (hn : n + 1 ≤ m) :
      B n - B 0 ≤ (n : ℝ) * (B (n+1) - B n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hi := ih (by omega)
      have hh := h n (by omega)
      have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ (n : ℝ) + 1 by positivity)
      push_cast
      linarith
  have hmono (k : ℕ) (hk : k ≤ m) (j : ℕ) (hj : j ≤ k) :
      (k : ℝ) * (B j - B 0) ≤ (j : ℝ) * (B k - B 0) := by
    induction k with
    | zero => simp [show j = 0 by omega]
    | succ k ih =>
      by_cases he : j = k+1
      · subst j; rfl
      by_cases hj₀ : j = 0
      · simp [hj₀]
      have hjk : j ≤ k := by omega
      have hrec := ih (by omega) hjk
      have hk0 : 0 < k := by
        omega
      have hrec₁ := mul_le_mul_of_nonneg_left hrec (show 0 ≤ (k : ℝ)+1 by positivity)
      have hrec₂ := mul_le_mul_of_nonneg_left (hedge k hk) (show 0 ≤ (j : ℝ) by positivity)
      have hcomb : (k : ℝ) * ((k+1 : ℝ) * (B j - B 0)) ≤
          (k : ℝ) * ((j : ℝ) * (B (k+1) - B 0)) := by linarith only [hrec₁, hrec₂]
      exact_mod_cast le_of_mul_le_mul_left hcomb (show 0 < (k : ℝ) by exact_mod_cast hk0)
  exact hmono m le_rfl

private theorem pow_derivative_interpolation_pos (A : ℕ → ℝ) (m j : ℕ) {K : ℝ}
    (hm : 0 < m) (hj : j ≤ m) (hK : 1 ≤ K) (hpos : ∀ k, 0 < A k)
    (h : ∀ n, n + 2 ≤ m → A (n+1)^2 ≤ K * A n * A (n+2)) :
    A j ≤ Real.exp (Real.log K / 2 * (j : ℝ) * ((m : ℝ) - j)) *
      A 0 ^ (1 - (j : ℝ) / m) * A m ^ ((j : ℝ) / m) := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  let B (n : ℕ) := Real.log (A n) + Real.log K / 2 * (n : ℝ)^2
  have hb (n : ℕ) (hn : n + 2 ≤ m) :
      B (n+1) - B n ≤ B (n+2) - B (n+1) := by
    have hl := Real.log_le_log (pow_pos (hpos (n+1)) 2) (h n hn)
    rw [Real.log_pow, Real.log_mul (mul_ne_zero hKpos.ne' (hpos n).ne') (hpos (n+2)).ne',
      Real.log_mul hKpos.ne' (hpos n).ne'] at hl
    dsimp only [B]
    push_cast at *
    linarith only [hl, show Real.log K / 2 * ((n : ℝ)+2)^2 + Real.log K / 2 * (n : ℝ)^2 -
      2 * (Real.log K / 2 * ((n : ℝ)+1)^2) = Real.log K by ring]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hle : Real.log (A j) ≤ Real.log K / 2 * (j : ℝ) * ((m : ℝ)-j) +
      Real.log (A 0) * (1 - (j : ℝ) / m) + Real.log (A m) * ((j : ℝ) / m) := by
    have hlog : (m : ℝ) * (Real.log (A j) -
        (Real.log K / 2 * (j : ℝ) * ((m : ℝ)-j) +
        Real.log (A 0) * (1 - (j : ℝ) / m) +
        Real.log (A m) * ((j : ℝ) / m))) ≤ 0 := by
      rw [show (m : ℝ) * (Real.log (A j) -
        (Real.log K / 2 * (j : ℝ) * ((m : ℝ)-j) +
        Real.log (A 0) * (1 - (j : ℝ) / m) + Real.log (A m) * ((j : ℝ) / m))) =
          (m : ℝ) * (B j - B 0) - (j : ℝ) * (B m - B 0) by
            dsimp [B]
            field_simp
            ring]
      linarith [discrete_chord B m hb j hj]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hlog hm')
  have he := Real.exp_le_exp.mpr hle
  rw [Real.exp_log (hpos j), Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos (hpos 0),
    ← Real.rpow_def_of_pos (hpos m)] at he
  exact he

/-- Intermediate nonnegative norms are bounded by the endpoint norms
when they satisfy a uniform adjacent interpolation inequality. -/
theorem carrier_derivative_interpolation (A : ℕ → ℝ) (m j : ℕ) {K : ℝ}
    (hm : 0 < m) (hj : j ≤ m) (hK : 1 ≤ K) (hn : ∀ k, 0 ≤ A k)
    (h : ∀ n, n+2 ≤ m → A (n+1)^2 ≤ K * A n * A (n+2)) :
    A j ≤ Real.exp (Real.log K / 2 * (j : ℝ) * ((m : ℝ) - j)) *
      A 0 ^ (1 - (j : ℝ) / m) * A m ^ ((j : ℝ) / m) := by
  let L := 𝓝[Set.Ioi 0] (0 : ℝ)
  have : NeBot L := nhdsWithin_Ioi_neBot le_rfl
  have hδ : ∀ᶠ δ in L, (0 : ℝ) < δ := self_mem_nhdsWithin
  have hB (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (hnm : n+2 ≤ m) :
      (max (A (n+1)) δ)^2 ≤ K * max (A n) δ * max (A (n+2)) δ := by
    rcases le_total (A (n+1)) δ with hh | hh
    · rw [max_eq_right hh]
      calc
        δ ^ 2 = 1 * δ * δ := by ring
        _ ≤ K * max (A n) δ * max (A (n+2)) δ := by gcongr <;> apply le_max_right
    · rw [max_eq_left hh]
      exact (h n hnm).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hK))
        (le_max_left _ _) (hn _) (mul_nonneg (zero_le_one.trans hK)
          ((hn _).trans (le_max_left _ _))))
  have ht (k : ℕ) : Tendsto (fun x => max (A k) x) L (𝓝 (A k)) := by
    have hId : Tendsto (fun x : ℝ => x) L (𝓝 0) := nhdsWithin_le_nhds
    simpa only [max_eq_left (hn k)] using
      (tendsto_const_nhds (x := A k)).max hId
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hj' : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
  have ha : 0 ≤ 1 - (j : ℝ) / m := sub_nonneg.mpr ((div_le_one hm').mpr hj')
  have hb : 0 ≤ (j : ℝ) / m := by positivity
  apply le_of_tendsto_of_tendsto (ht j)
    (((tendsto_const_nhds.mul ((ht 0).rpow_const (Or.inr ha))).mul ((ht m).rpow_const (Or.inr hb))))
  filter_upwards [hδ] with δ hδ
  exact pow_derivative_interpolation_pos (fun n => max (A n) δ) m j hm hj hK
    (fun _ => hδ.trans_le (le_max_right _ _)) (hB δ hδ)

end QG.Scalar.Geometry.AuxiliaryPrice
