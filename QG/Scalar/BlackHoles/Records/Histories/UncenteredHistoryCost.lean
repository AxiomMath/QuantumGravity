import QG.Scalar.BlackHoles.Records.Histories.HistoryTraceBudget
import QG.Scalar.BlackHoles.Records.Histories.MatrixNormBridge

/-! The additive one-port budget for a path-dependent input. -/

noncomputable section
open scoped Classical Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The terms in the one-port recursion outside its squared-probability
coefficient cost at most four times the squared joint trace-norm budget
divided by the floor dimension. The input coefficients may depend on the
selected path. -/
theorem selectedHistory_additiveCost_le_of_fixed_suffix (hR : 0 < R)
    (S : Finset (Path t)) (u : t.Port) {e floor : ℕ} (he : 0 < e) (hf : floor ≤ e)
    (τ : Path t) (hS : ∀ π ∈ S, ∀ j : t.Port, u.val + 1 ≤ j.val → π j = τ j)
    {a : Type*} [Fintype a] (X : a → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (c : Path t → a → ℂ) (hc : ∀ π j, ‖c π j‖ ≤ 1) :
    let p (k : Fin (s₀ + 1)) := contactLaw t u (historyParentLevel t u e k) k.val
    let dim (k : Fin (s₀ + 1)) := (D d R (historyParentLevel t u e k) : ℝ)
    let A (z : Draw t) (k : Fin (s₀ + 1)) :=
      selectedHistoryParentMatrix t z S u e k (fun π => ∑ j, c π j • X j)
    let L := ∑ j, matrixTraceNorm (X j)
    realAverage (fun z =>
      (∑ k ∈ historyParentCounts t u e,
        ((2 * (p k / dim k)) * ‖A z k‖ ^ 2 + (p k / dim k) * ‖(A z k).trace‖ ^ 2)) +
      (∑ k ∈ historyParentCounts t u e, ‖(A z k).trace‖) ^ 2 / (D d R e : ℝ)) ≤
      4 * L ^ 2 / (D d R floor : ℝ) := by
  let p (k : Fin (s₀ + 1)) := contactLaw t u (historyParentLevel t u e k) k.val
  let dim (k : Fin (s₀ + 1)) := (D d R (historyParentLevel t u e k) : ℝ)
  let A (z : Draw t) (k : Fin (s₀ + 1)) :=
    selectedHistoryParentMatrix t z S u e k (fun π => ∑ j, c π j • X j)
  let L := ∑ j, matrixTraceNorm (X j)
  let I := historyParentCounts t u e
  let Df := (D d R floor : ℝ)
  let De := (D d R e : ℝ)
  have hDf : 0 < Df := by
    change (0 : ℝ) < (D d R floor : ℝ)
    exact_mod_cast dim_pos d R floor
  have hDe : Df ≤ De := by
    change (D d R floor : ℝ) ≤ (D d R e : ℝ)
    exact_mod_cast dimension_mono d hR hf
  have hp (k : Fin (s₀+1)) (hk : k ∈ I) : p k / dim k ≤ 1 / Df := by
    have hf' : floor ≤ historyParentLevel t u e k := hf.trans (Nat.le_add_right _ _)
    have hd : Df ≤ dim k := by
      change (D d R floor : ℝ) ≤ (D d R (historyParentLevel t u e k) : ℝ)
      exact_mod_cast dimension_mono d hR hf'
    have hk' := (mem_historyParentCounts t u e k).mp hk
    have hp₁ : p k ≤ 1 := by
      rw [← contactLaw_sum t hR u hk']
      exact Finset.single_le_sum
        (f := fun l : Fin (s₀ + 1) => contactLaw t u (historyParentLevel t u e k) l.val)
        (fun l _ => contactLaw_nonneg t hR u _ l.val) (Finset.mem_univ k)
    exact (div_le_div_of_nonneg_right hp₁ (hDf.le.trans hd)).trans
      (one_div_le_one_div_of_le hDf hd)
  have hpoint (z : Draw t) :
      (∑ k ∈ I, ((2 * (p k / dim k)) * ‖A z k‖ ^ 2 +
        (p k / dim k) * ‖(A z k).trace‖ ^ 2)) +
      (∑ k ∈ I, ‖(A z k).trace‖) ^ 2 / De ≤ 4 * L ^ 2 / Df := by
    let b (k : Fin (s₀ + 1)) := matrixTraceNorm (A z k)
    have hb (k : Fin (s₀ + 1)) : 0 ≤ b k := matrixTraceNorm_nonneg _
    have hsum : (∑ k ∈ I, b k) ≤ L :=
      selectedHistoryParentMatrix_traceNorm_sum_le_of_fixed_suffix t hR z S u he τ hS X c hc
    have hsquare : (∑ k ∈ I, b k) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hb k) hsum 2
    have hlocal : (∑ k ∈ I, ((2 * (p k / dim k)) * ‖A z k‖ ^ 2 +
        (p k / dim k) * ‖(A z k).trace‖ ^ 2)) ≤ (3 / Df) * L ^ 2 := by
      calc
        _ ≤ ∑ k ∈ I, (3 / Df) * b k ^ 2 := by
          apply Finset.sum_le_sum
          intro k hk
          have hF := pow_le_pow_left₀ (norm_nonneg _)
            (matrixFrobenius_le_traceNorm (A z k)) 2
          have hT := pow_le_pow_left₀ (norm_nonneg _)
            (matrixTrace_abs_le_traceNorm (A z k)) 2
          change ‖A z k‖ ^ 2 ≤ b k ^ 2 at hF
          change ‖(A z k).trace‖ ^ 2 ≤ b k ^ 2 at hT
          calc
            _ ≤ (2 * (1 / Df)) * b k ^ 2 + (1 / Df) * b k ^ 2 := by
              apply add_le_add
              · exact mul_le_mul (mul_le_mul_of_nonneg_left (hp k hk) (by norm_num)) hF
                  (sq_nonneg _) (by positivity)
              · exact mul_le_mul (hp k hk) hT (sq_nonneg _) (by positivity)
            _ = _ := by ring
        _ = (3 / Df) * ∑ k ∈ I, b k ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => hb k).trans hsquare) (by positivity)
    have hcross : (∑ k ∈ I, ‖(A z k).trace‖) ^ 2 / De ≤ L ^ 2 / Df := by
      have hh : (∑ k ∈ I, ‖(A z k).trace‖) ≤ ∑ k ∈ I, b k :=
        Finset.sum_le_sum fun k _ => matrixTrace_abs_le_traceNorm (A z k)
      calc
        _ ≤ (∑ k ∈ I, ‖(A z k).trace‖) ^ 2 / Df :=
          div_le_div_of_nonneg_left (sq_nonneg _) hDf hDe
        _ ≤ _ := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => norm_nonneg _) (hh.trans hsum) 2)
          hDf.le
    exact (add_le_add hlocal hcross).trans_eq (by ring)
  change realAverage (fun z =>
    (∑ k ∈ I, ((2 * (p k / dim k)) * ‖A z k‖ ^ 2 +
      (p k / dim k) * ‖(A z k).trace‖ ^ 2)) +
    (∑ k ∈ I, ‖(A z k).trace‖) ^ 2 / De) ≤ 4 * L ^ 2 / Df
  have : Nonempty (Draw t) := by
    obtain ⟨_, _, hl, _⟩ := t.layers
    exact ⟨fun _ => (fun _ _ => ⟨0, (Nat.zero_le _).trans_lt hl⟩, 0)⟩
  have hcard : (Fintype.card (Draw t) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [realAverage_formula]
  calc
    _ ≤ (∑ _z : Draw t, 4 * L ^ 2 / Df) / (Fintype.card (Draw t) : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => hpoint z) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]

end QG.Scalar.Records
