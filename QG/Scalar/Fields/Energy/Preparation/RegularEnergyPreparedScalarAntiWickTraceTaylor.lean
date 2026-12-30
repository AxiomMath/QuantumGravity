import QG.Scalar.Geometry.CalibrationNative.NativeGaussianComparison
import Mathlib.Analysis.Calculus.Taylor

/-! Taylor expansion along the two opposite Gaussian displacements. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem regularTraceTaylor_remainder {B : E → ℝ} {n : ℕ}
    (hB : ContDiff ℝ (n + 1 : ℕ) B) {M : ℝ}
    (hM : ∀ z, ‖iteratedFDeriv ℝ (n + 1) B z‖ ≤ M) (x u : E) :
    ‖B (x + u) - ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ k B x (fun _ => u)‖ ≤
      (M * ‖u‖ ^ (n + 1)) / (n.factorial : ℝ) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let g (t : ℝ) := B (x + t • u)
  have hL (t : ℝ) : L t = t • u := rfl
  have hShift : ContDiff ℝ (n + 1 : ℕ) (fun z : E => B (x + z)) :=
    hB.comp (contDiff_const.add contDiff_id)
  have hg : ContDiff ℝ (n + 1 : ℕ) g := hShift.comp L.contDiff
  have hDiff (k : ℕ) (hk : k ≤ n + 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k g (Icc 0 1) t =
        iteratedFDeriv ℝ k B (x + t • u) (fun _ => u) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg.of_le (by exact_mod_cast hk)).contDiffAt ht, iteratedDeriv_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ k ((fun z : E => B (x + z)) ∘ ⇑L) t (fun _ => 1) = _
    rw [L.iteratedFDeriv_comp_right hShift t (by exact_mod_cast hk),
      iteratedFDeriv_comp_add_left]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL, one_smul]
  have hTaylor := taylor_mean_remainder_bound (n := n) zero_le_one hg.contDiffOn
    (right_mem_Icc.mpr zero_le_one) (C := M * ‖u‖ ^ (n + 1)) fun t ht => by
      rw [hDiff (n + 1) le_rfl t ht]
      exact ((iteratedFDeriv ℝ (n + 1) B (x + t • u)).le_opNorm _).trans (by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          using mul_le_mul_of_nonneg_right (hM (x + t • u)) (pow_nonneg (norm_nonneg u) _))
  have hPoly : taylorWithinEval g n (Icc 0 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹) *
        iteratedFDeriv ℝ k B x (fun _ => u) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hDiff k (Nat.le_of_lt (Finset.mem_range.mp hk)) 0 (left_mem_Icc.mpr zero_le_one)]
    simp
  simpa only [hPoly, g, one_smul, sub_zero, one_pow, mul_one] using hTaylor

/-- The ordinary Gaussian is even, so the affine and cubic terms cancel
under the average of the two Taylor polynomials. -/
private theorem regularTraceTaylor_even {B : E → ℝ} (hB : ContDiff ℝ 4 B) {M : ℝ}
    (hM : ∀ z, ‖iteratedFDeriv ℝ 4 B z‖ ≤ M) (x u : E) :
    ‖(B (x + u) + B (x - u)) / 2 - B x -
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 B x (fun _ => u)‖ ≤
      M * ‖u‖ ^ 4 / 6 := by
  let Q (v : E) := ∑ k ∈ Finset.range 4,
    ((k.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ k B x (fun _ => v)
  have h₁ : ‖B (x + u) - Q u‖ ≤ M * ‖u‖ ^ 4 / 6 := by
    simpa [Q, Nat.factorial] using regularTraceTaylor_remainder (n := 3) hB hM x u
  have h₂ : ‖B (x - u) - Q (-u)‖ ≤ M * ‖u‖ ^ 4 / 6 := by
    simpa [Q, Nat.factorial, sub_eq_add_neg] using regularTraceTaylor_remainder (n := 3) hB hM x (-u)
  have hNeg (k : ℕ) :
      iteratedFDeriv ℝ k B x (fun _ => -u) =
        (-1 : ℝ) ^ k * iteratedFDeriv ℝ k B x (fun _ => u) := by
    simp only [← neg_one_smul ℝ u, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hQ : Q u + Q (-u) = 2 * B x + iteratedFDeriv ℝ 2 B x (fun _ => u) := by
    simp only [Q, Finset.sum_range_succ, Finset.sum_range_zero, hNeg, iteratedFDeriv_zero_apply]
    norm_num [Nat.factorial]
    ring
  have hSplit :
      (B (x + u) + B (x - u)) / 2 - B x -
          (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 B x (fun _ => u) =
        ((B (x + u) - Q u) + (B (x - u) - Q (-u))) / 2 := by
    linarith only [hQ]
  rw [hSplit, norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hSum := (norm_add_le (B (x + u) - Q u) (B (x - u) - Q (-u))).trans (add_le_add h₁ h₂)
  linarith

end QG.Scalar.Fields
