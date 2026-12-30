import QG.Boson.Primitive
import QG.Boson.WhiteSymbol

/-! At fixed positive lower frequency of one leg, the relative dyadic
cutoff confines every leg of the contracted cubic to a fixed annulus. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson WhiteSymbol

set_option maxHeartbeats 1000000 in
/-- A uniform lower support bound for all three legs of the actual relative cutoff. -/
theorem sharpReturn_shearCut_annulus (cut : ShearCut) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ (k : Shell 3) (i : Fin 3), δ ≤ ‖k i‖ →
      cut.weight k ≠ 0 → ∀ j : Fin 3, ε ≤ ‖k j‖ ∧ ‖k j‖ ≤ 2 / (2 : ℝ)^cut.first := by
  let R := 2 / δ
  let C := R * Real.sqrt (Real.log (2 + R))
  have hR : 0 < R := by dsimp [R]; positivity
  have hlog : 0 < Real.log (2 + R) := Real.log_pos (by linarith)
  have hC : 0 < C := mul_pos hR (Real.sqrt_pos_of_pos hlog)
  refine ⟨1 / C, by positivity, fun k i hi hw j => ?_⟩
  let v := Real.sqrt (∑ l, ‖k l‖ ^ 2)
  let rj (l : ℕ) := (2 : ℝ) ^ (l + cut.first)
  let term (l : ℕ) := cut.rho (rj l * v) *
    ∏ a, cut.mu (rj l * Real.sqrt (Real.log (2 + rj l)) * ‖k a‖)
  have hex : ∃ l, term l ≠ 0 := by
    by_contra! he
    exact hw (show (∑' l, term l) = 0 by simp only [he, tsum_zero])
  obtain ⟨l, hl⟩ := hex
  let r := rj l
  have hr : 0 < r := by dsimp [r, rj]; positivity
  have hρ : cut.rho (r * v) ≠ 0 := fun hz => hl (show cut.rho (r*v) * _ = 0 by rw [hz, zero_mul])
  have hs := cut.support (subset_tsupport cut.rho (Function.mem_support.mpr hρ))
  have hlarge (a : Fin 3) : r * ‖k a‖ ≤ 2 := by
    have hsum : 0 ≤ ∑ b : Fin 3, ‖k b‖ ^ 2 :=
      Finset.sum_nonneg fun b _ => sq_nonneg ‖k b‖
    have hn : ‖k a‖ ≤ v :=
      (Real.le_sqrt (norm_nonneg (k a)) hsum).mpr
        (Finset.single_le_sum (f := fun b : Fin 3 => ‖k b‖ ^ 2)
          (fun b _ => sq_nonneg ‖k b‖) (Finset.mem_univ a))
    exact (mul_le_mul_of_nonneg_left hn hr.le).trans hs.2.le
  have hsmall : 1 < r * Real.sqrt (Real.log (2 + r)) * ‖k j‖ := by
    by_contra! hh
    have hz : (∏ a : Fin 3, cut.mu (r * Real.sqrt (Real.log (2 + r)) * ‖k a‖)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (cut.step.2.1 _ hh)
    exact hl (show cut.rho (r * v) * _ = 0 by rw [hz, mul_zero])
  have hrR : r ≤ R := (le_div_iff₀ hδ).mpr
    ((mul_le_mul_of_nonneg_left hi hr.le).trans (hlarge i))
  have hmul : r * Real.sqrt (Real.log (2 + r)) ≤ C :=
    mul_le_mul hrR (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (add_le_add_right hrR 2)))
      (Real.sqrt_nonneg _) hR.le
  have hfirst : (2 : ℝ) ^ cut.first ≤ r :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_left cut.first l)
  refine ⟨(div_le_iff₀ hC).mpr ?_, (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^cut.first)).mpr ?_⟩
  · rw [mul_comm]
    exact hsmall.le.trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hfirst (norm_nonneg _)).trans (hlarge j)

end QG.Scalar.Fields
