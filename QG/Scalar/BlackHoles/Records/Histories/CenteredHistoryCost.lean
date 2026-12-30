import QG.Scalar.BlackHoles.Records.Histories.HistoryTrace

/-! The averaged trace terms in the centered selected-history recursion. -/

noncomputable section
open scoped Classical Matrix
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem historyAverage_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ z, f z ≤ g z) : realAverage f ≤ realAverage g := by
  simp only [realAverage_formula]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => h z) (Nat.cast_nonneg _)

private theorem historyAverage_weighted_sum {Ω I : Type*} [Fintype Ω]
    (s : Finset I) (c : ℝ) (f : Ω → I → ℝ) :
    realAverage (fun z => c * ∑ i ∈ s, f z i) =
      c * ∑ i ∈ s, realAverage (fun z => f z i) := by
  simp only [realAverage_formula, ← Finset.mul_sum, mul_div_assoc, ← Finset.sum_div]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Ω))]

/-- For a constant traceless input and a fixed suffix, the two trace terms
in the selected-history second-moment recursion have one floor dimension
from the local trace costs in addition to the RMS discrepancy cost. -/
theorem selectedHistory_traceCost_le_of_fixed_suffix (hR : 0 < R)
    (S : Finset (Path t)) (u : t.Port) {e floor : ℕ} (he : floor ≤ e)
    (τ : Path t) (hS : ∀ π ∈ S, ∀ j : t.Port, u.val + 1 ≤ j.val → π j = τ j)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hX : X.trace = 0) :
    let p (k : Fin (s₀ + 1)) := contactLaw t u (historyParentLevel t u e k) k.val
    let dim (k : Fin (s₀ + 1)) := (D d R (historyParentLevel t u e k) : ℝ)
    realAverage (fun z =>
      (∑ k ∈ historyParentCounts t u e, (p k / dim k) *
        ‖Matrix.trace (selectedHistoryParentMatrix t z S u e k (fun _ => X))‖ ^ 2) +
      (∑ k ∈ historyParentCounts t u e,
        ‖Matrix.trace (selectedHistoryParentMatrix t z S u e k (fun _ => X))‖) ^ 2 /
        (D d R e : ℝ)) ≤
      (s₀ + 2 : ℝ) * (s₀ + 1 : ℝ) *
        (2 * u.val * Real.sqrt (2 * (s₀ + 1) / (D d R floor : ℝ)) * matrixTraceNorm X) ^ 2 /
        (D d R floor : ℝ) := by
  let p (k : Fin (s₀ + 1)) := contactLaw t u (historyParentLevel t u e k) k.val
  let dim (k : Fin (s₀ + 1)) := (D d R (historyParentLevel t u e k) : ℝ)
  let I := historyParentCounts t u e
  let Df := (D d R floor : ℝ)
  let De := (D d R e : ℝ)
  let A (z : Draw t) (k : Fin (s₀ + 1)) := ‖(selectedHistoryParentMatrix t z S u e k
    (fun _ => X)).trace‖
  let L := 2 * (u.val : ℝ) * Real.sqrt (2 * (s₀ + 1) / Df) * matrixTraceNorm X
  have hDf : 0 < Df := by
    change (0 : ℝ) < (D d R floor : ℝ)
    exact_mod_cast dim_pos d R floor
  have hDe : Df ≤ De := by
    change (D d R floor : ℝ) ≤ (D d R e : ℝ)
    exact_mod_cast dimension_mono d hR he
  have hL : 0 ≤ L := by unfold L; positivity [matrixTraceNorm_nonneg X]
  have hparent (k : Fin (s₀+1)) : floor ≤ historyParentLevel t u e k := by
    exact he.trans (Nat.le_add_right _ _)
  have hp (k : Fin (s₀+1)) (hk : k ∈ I) : p k / dim k ≤ 1 / Df := by
    have hd : Df ≤ dim k := by
      change (D d R floor : ℝ) ≤ (D d R (historyParentLevel t u e k) : ℝ)
      exact_mod_cast dimension_mono d hR (hparent k)
    have hk' := (mem_historyParentCounts t u e k).mp hk
    have hp₁ : p k ≤ 1 := by
      rw [← contactLaw_sum t hR u hk']
      exact Finset.single_le_sum
        (f := fun l : Fin (s₀ + 1) => contactLaw t u (historyParentLevel t u e k) l.val)
        (fun l _ => contactLaw_nonneg t hR u _ l.val) (Finset.mem_univ k)
    exact (div_le_div_of_nonneg_right hp₁ (hDf.le.trans hd)).trans
      (one_div_le_one_div_of_le hDf hd)
  have hcount : (I.card : ℝ) ≤ (s₀+1 : ℝ) := by
    have h := Finset.card_le_univ I
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hrms (k : Fin (s₀+1)) : finiteRms (fun z => A z k) ≤ L := by
    have hsub : ∀ π ∈ S.filter (fun π => π u = k), ∀ j : t.Port,
        u.val ≤ j.val → π j = Function.update τ u k j := by
      intro π hπ j hj
      obtain ⟨hπ, hk⟩ := Finset.mem_filter.mp hπ
      by_cases hju : j = u
      · subst j
        rw [Function.update_self]
        exact hk
      · rw [Function.update_of_ne hju]
        apply hS π hπ j
        have hne : j.val ≠ u.val := fun h => hju (Fin.ext h)
        omega
    have hb := finiteRms_selectedHistoryMatrix_trace_of_fixed_suffix t hR
      (S.filter (fun π => π u = k)) u.isLt.le (Function.update τ u k) hsub (hparent k) X hX
    change finiteRms (fun z => A z k) ≤ _ at hb
    refine hb.trans_eq ?_
    unfold L Df
    ring
  have hA₂ (k : Fin (s₀+1)) : realAverage (fun z => A z k ^ 2) ≤ L ^ 2 := by
    have hnonneg : 0 ≤ finiteRms (fun z => A z k) := by unfold finiteRms; positivity
    rw [← finiteRms_sq]
    exact (sq_le_sq₀ hnonneg hL).mpr (hrms k)
  have hc (z : Draw t) :
      (∑ k ∈ I, A z k) ^ 2 ≤ (s₀ + 1 : ℝ) * ∑ k ∈ I, A z k ^ 2 := by
    have hh : (∑ k ∈ I, A z k) ^ 2 ≤ (I.card : ℝ) * ∑ k ∈ I, A z k ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (A z)
    exact hh.trans (mul_le_mul_of_nonneg_right hcount (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hpoint (z : Draw t) :
      (∑ k ∈ I, (p k / dim k) * A z k ^ 2) + (∑ k ∈ I, A z k) ^ 2 / De ≤
        ((s₀ + 2 : ℝ) / Df) * ∑ k ∈ I, A z k ^ 2 := by
    have hb₁ : (∑ k ∈ I, (p k / dim k) * A z k ^ 2) ≤
        (1 / Df) * ∑ k ∈ I, A z k ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hp k hk) (sq_nonneg _)
    have hb₂ : (∑ k ∈ I, A z k) ^ 2 / De ≤
        ((s₀ + 1 : ℝ) / Df) * ∑ k ∈ I, A z k ^ 2 := by
      calc
        _ ≤ (∑ k ∈ I, A z k) ^ 2 / Df := div_le_div_of_nonneg_left (sq_nonneg _) hDf hDe
        _ ≤ ((s₀ + 1 : ℝ) * ∑ k ∈ I, A z k ^ 2) / Df :=
          div_le_div_of_nonneg_right (hc z) hDf.le
        _ = _ := by ring
    refine (add_le_add hb₁ hb₂).trans_eq ?_
    ring
  change realAverage (fun z => (∑ k ∈ I, (p k / dim k) * A z k ^ 2) +
    (∑ k ∈ I, A z k) ^ 2 / De) ≤ (s₀ + 2 : ℝ) * (s₀ + 1 : ℝ) * L ^ 2 / Df
  calc
    _ ≤ realAverage (fun z => ((s₀ + 2 : ℝ) / Df) * ∑ k ∈ I, A z k ^ 2) :=
      historyAverage_mono hpoint
    _ = ((s₀ + 2 : ℝ) / Df) * ∑ k ∈ I, realAverage (fun z => A z k ^ 2) :=
      historyAverage_weighted_sum I _ _
    _ ≤ ((s₀ + 2 : ℝ) / Df) * ∑ _k ∈ I, L ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hA₂ k) (by positivity)
    _ ≤ ((s₀ + 2 : ℝ) / Df) * ((s₀ + 1 : ℝ) * L ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount (sq_nonneg _)) (by positivity)
    _ = _ := by ring

end QG.Scalar.Records
