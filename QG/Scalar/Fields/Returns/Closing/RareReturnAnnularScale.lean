import QG.Boson.DyadicBound

/-! A dyadic cutoff shell meeting a dilated annulus confines every momentum. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

private theorem cutoff_scale (cut : ShearCut) (k : Shell 3) (h : cut.weight k ≠ 0) :
    ∃ r : ℝ, (2 : ℝ) ^ cut.first ≤ r ∧
      (∀ j, r * ‖k j‖ ≤ 2) ∧
      (∀ j, 1 < r * Real.sqrt (Real.log (2 + r)) * ‖k j‖) := by
  let v := Real.sqrt (∑ i, ‖k i‖ ^ 2)
  let rj (j : ℕ) := (2 : ℝ) ^ (j + cut.first)
  let term (j : ℕ) := cut.rho (rj j * v) * ∏ i, cut.mu (rj j * Real.sqrt (Real.log (2 + rj j)) * ‖k i‖)
  have he : ∃ j, term j ≠ 0 := by
    by_contra! he
    exact h (show (∑' j, term j) = 0 by simp only [he, tsum_zero])
  obtain ⟨j, hj⟩ := he
  let r := rj j
  have hr : 0 ≤ r := by positivity
  have hρ : cut.rho (r * v) ≠ 0 := by
    intro hz
    exact hj (show cut.rho (r * v) * _ = 0 by rw [hz, zero_mul])
  have hs := cut.support (subset_tsupport cut.rho (Function.mem_support.mpr hρ))
  refine ⟨r, pow_le_pow_right₀ (by norm_num) (Nat.le_add_left cut.first j), fun i => ?_, fun i => ?_⟩
  · have hi : ‖k i‖ ≤ v :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
        (Finset.single_le_sum (f := fun j : Fin 3 => ‖k j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact (mul_le_mul_of_nonneg_left hi hr).trans hs.2.le
  · by_contra! hh
    have hz : (∏ a : Fin 3, cut.mu (r * Real.sqrt (Real.log (2 + r)) * ‖k a‖)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (cut.step.2.1 _ hh)
    exact hj (show cut.rho (r * v) * _ = 0 by rw [hz, mul_zero])

/-- A common logarithmic factor for a shell meeting the incident annulus. -/
def rareReturn_annularLog (δ L : ℝ) : ℝ :=
  max 1 (Real.sqrt (Real.log (2 + (1 + 2 / δ) * L)))

theorem rareReturn_cutoff_annular_scale (cut : ShearCut) {δ M L : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 < L) (k : Shell 3)
    (hw : cut.weight k ≠ 0) (i : Fin 3) (hi : δ / L ≤ ‖k i‖ ∧ ‖k i‖ ≤ M / L)
    (j : Fin 3) :
    δ / (2 * L * rareReturn_annularLog δ L) ≤ ‖k j‖ ∧
      ‖k j‖ ≤ 2 * (1 + M) * rareReturn_annularLog δ L / L := by
  obtain ⟨r, hr₀, hlarge, hsmall⟩ := cutoff_scale cut k hw
  let H := rareReturn_annularLog δ L
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r := (by positivity : 0 < (2 : ℝ)^cut.first).trans_le hr₀
  have hrL : r * (δ / L) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hi.1 hr.le).trans (hlarge i)
  have hrδ : r ≤ 2 * L / δ := by
    rw [← mul_div_assoc, div_le_iff₀ hL] at hrL
    exact (le_div_iff₀ hδ).mpr hrL
  have hrH : Real.sqrt (Real.log (2 + r)) ≤ H := by
    refine le_trans (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) ?_)) (le_max_right _ _)
    apply add_le_add_right
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    linarith
  have hrk : 1 ≤ (2 * L / δ) * H * ‖k j‖ :=
    (hsmall j).le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hrδ hrH (Real.sqrt_nonneg _) (by positivity)) (norm_nonneg _))
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2 * L * H)).mpr
    have h := mul_le_mul_of_nonneg_left hrk hδ.le
    rw [mul_one] at h
    calc
      δ ≤ δ * ((2 * L / δ) * H * ‖k j‖) := h
      _ = ‖k j‖ * (2 * L * H) := by field_simp
  · have hLr : L ≤ r * ((1 + M) * H) := by
      have h := (hsmall i).le.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hrH hr.le) hi.2 (norm_nonneg _) (by positivity))
      rw [← mul_div_assoc, le_div_iff₀ hL, one_mul] at h
      calc
        L ≤ r * H * M := h
        _ = r * (M * H) := by ring
        _ ≤ r * ((1 + M) * H) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hH.le) hr.le
    apply (le_div_iff₀ hL).mpr
    calc
      ‖k j‖ * L ≤ ‖k j‖ * (r * ((1 + M) * H)) :=
        mul_le_mul_of_nonneg_left hLr (norm_nonneg _)
      _ = (r * ‖k j‖) * ((1 + M) * H) := by ring
      _ ≤ 2 * ((1 + M) * H) := mul_le_mul_of_nonneg_right (hlarge j) (by positivity)
      _ = _ := by ring

end QG.Scalar.Fields
