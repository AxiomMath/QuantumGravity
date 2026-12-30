import QG.Scalar.BlackHoles.Records.Histories.ContactChildren
import QG.Scalar.BlackHoles.Records.Histories.HistoryParents
import QG.Scalar.BlackHoles.Records.Histories.UncenteredHistoryCost

/-! The full-setting second moment at an actual step of the selected history
recursion. The parent matrices are functions of the earlier port settings. -/

noncomputable section
open scoped Classical ComplexConjugate Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The squared Frobenius moment of a fixed selection of actual histories. -/
def selectedHistorySecondMoment (S : Finset (Path t)) (m e : ℕ)
    (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) : ℝ :=
  realAverage fun z => ‖selectedHistoryMatrix t z S m e X‖ ^ 2

private theorem historyRealAverage_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    realAverage (fun z => f z + g z) = realAverage f + realAverage g := by
  simp only [realAverage_formula, Finset.sum_add_distrib, add_div]

private theorem historyRealAverage_sum {Ω ι : Type*} [Fintype Ω]
    (I : Finset ι) (f : Ω → ι → ℝ) :
    realAverage (fun z => ∑ i ∈ I, f z i) = ∑ i ∈ I, realAverage (fun z => f z i) := by
  simp only [realAverage_formula, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem historyRealAverage_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    realAverage (fun z => c * f z) = c * realAverage f := by
  simp only [realAverage_formula, ← Finset.mul_sum, mul_div_assoc]

private theorem historyRealAverage_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ z, f z ≤ g z) : realAverage f ≤ realAverage g := by
  simp only [realAverage_formula]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => h z) (Nat.cast_nonneg _)

private theorem historyRealAverage_resample_first {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] [Nonempty α] (u : ι) (f : (ι → α × β) → ℝ) :
    realAverage f = realAverage (fun z : ι → α × β =>
      realAverage (fun a : α => f (Function.update z u (a,(z u).2)))) := by
  unfold realAverage
  rw [uniformAverage_resample_first u]
  have h (g : α → ℝ) : uniformAverage (fun a => (g a : ℂ)) =
      ((uniformAverage fun a => (g a : ℂ)).re : ℂ) := by
    unfold uniformAverage
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  exact congrArg Complex.re (congrArg uniformAverage (funext fun z => h _))


set_option maxHeartbeats 800000 in
/-- Averaging the common-end conditional bound gives the actual recursion.
The diagonal term keeps its occupation-probability coefficient. -/
theorem selectedHistorySecondMoment_succ (hR : 0 < R) (S : Finset (Path t))
    (u : t.Port) {e : ℕ} (he : 0 < e)
    (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    let p (k : Fin (s₀+1)) := contactLaw t u (historyParentLevel t u e k) k.val
    let dim (k : Fin (s₀+1)) := (D d R (historyParentLevel t u e k) : ℝ)
    selectedHistorySecondMoment t S (u.val+1) e X ≤
      (∑ k ∈ historyParentCounts t u e, (p k ^ 2 + 2 * (p k / dim k)) *
        selectedHistorySecondMoment t (S.filter fun π => π u = k)
          u.val (historyParentLevel t u e k) X) +
      realAverage (fun z =>
        (∑ k ∈ historyParentCounts t u e, (p k / dim k) *
          ‖Matrix.trace (selectedHistoryParentMatrix t z S u e k X)‖ ^ 2) +
        (∑ k ∈ historyParentCounts t u e,
          ‖Matrix.trace (selectedHistoryParentMatrix t z S u e k X)‖) ^ 2 / (D d R e : ℝ)) := by
  let I := ↑(historyParentCounts t u e)
  let p (k : Fin (s₀+1)) := contactLaw t u (historyParentLevel t u e k) k.val
  let dim (k : Fin (s₀+1)) := (D d R (historyParentLevel t u e k) : ℝ)
  let A (z : Draw t) (k : Fin (s₀+1)) := selectedHistoryParentMatrix t z S u e k X
  have hconditional (z : Draw t) :
      realAverage (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
        ‖selectedHistoryMatrix t (Function.update z u (a,(z u).2)) S (u.val+1) e X‖ ^ 2) ≤
      (∑ k ∈ historyParentCounts t u e, ((p k ^ 2 + 2 * (p k / dim k)) * ‖A z k‖ ^ 2 +
        (p k / dim k) * ‖Matrix.trace (A z k)‖ ^ 2)) +
      (∑ k ∈ historyParentCounts t u e, ‖Matrix.trace (A z k)‖) ^ 2 / (D d R e : ℝ) := by
    simp only [selectedHistoryMatrix_succ t hR _ S u he, selectedHistoryParentMatrix_update]
    have h := vacuumContact_children_frobenius t hR u z e
      (fun k : I => historyParentLevel t u e k)
      (fun k => (mem_historyParentCounts t u e k).mp k.property)
      (fun _ _ h => Subtype.ext (historyParentLevel_injective t u e h))
      (fun k => k.val.val) (fun k => historyParentLevel_sub t u e k) (fun k => A z k)
    dsimp only at h
    let C (a : Fin 3 → Fin 4 → Fin t.modulus) (k : Fin (s₀+1)) :=
      vacuumContactChildAtEnd t u (Function.update z u (a,(z u).2)) k.val
        (historyParentLevel_sub t u e k) (A z k)
    let b (k : Fin (s₀+1)) := (p k ^ 2 + 2 * (p k / dim k)) * ‖A z k‖ ^ 2 +
      (p k / dim k) * ‖Matrix.trace (A z k)‖ ^ 2
    let v (k : Fin (s₀+1)) := ‖Matrix.trace (A z k)‖
    change realAverage (fun a => ‖∑ k : I, C a k‖ ^ 2) ≤
      (∑ k : I, b k) + (∑ k : I, v k) ^ 2 / (D d R e : ℝ) at h
    have heq (a) : (∑ k : I, C a k) = ∑ k ∈ historyParentCounts t u e, C a k :=
      Finset.sum_coe_sort _ (C a)
    simp_rw [heq] at h
    rw [Finset.sum_coe_sort (historyParentCounts t u e) b,
      Finset.sum_coe_sort (historyParentCounts t u e) v] at h
    exact h
  let : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
  dsimp only
  unfold selectedHistorySecondMoment
  rw [historyRealAverage_resample_first u]
  refine (historyRealAverage_mono hconditional).trans_eq ?_
  simp only [Finset.sum_add_distrib, add_assoc]
  rw [historyRealAverage_add, historyRealAverage_sum]
  simp only [historyRealAverage_mul, A, selectedHistoryParentMatrix]
  rfl

/-- With a fixed suffix the uncentered estimate charges all the dimension
corrections additively, leaving precisely the squared contact probability. -/
theorem selectedHistorySecondMoment_succ_squared (hR : 0 < R) (S : Finset (Path t))
    (u : t.Port) {e floor : ℕ} (he : 0 < e) (hf : floor ≤ e)
    (τ : Path t) (hS : ∀ π ∈ S, ∀ j : t.Port, u.val+1 ≤ j.val → π j = τ j)
    {a : Type*} [Fintype a] (X : a → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (c : Path t → a → ℂ) (hc : ∀ π j, ‖c π j‖ ≤ 1) :
    let Y (π : Path t) := ∑ j, c π j • X j
    let p (k : Fin (s₀+1)) := contactLaw t u (historyParentLevel t u e k) k.val
    selectedHistorySecondMoment t S (u.val+1) e Y ≤
      (∑ k ∈ historyParentCounts t u e, p k ^ 2 *
        selectedHistorySecondMoment t (S.filter fun π => π u = k)
          u.val (historyParentLevel t u e k) Y) +
      4 * (∑ j, matrixTraceNorm (X j)) ^ 2 / (D d R floor : ℝ) := by
  let Y (π : Path t) := ∑ j, c π j • X j
  let p (k : Fin (s₀+1)) := contactLaw t u (historyParentLevel t u e k) k.val
  let dim (k : Fin (s₀+1)) := (D d R (historyParentLevel t u e k) : ℝ)
  let A (z : Draw t) (k : Fin (s₀+1)) := selectedHistoryParentMatrix t z S u e k Y
  have hsplit :
      (∑ k ∈ historyParentCounts t u e, (2 * (p k / dim k)) *
        selectedHistorySecondMoment t (S.filter fun π => π u = k)
          u.val (historyParentLevel t u e k) Y) =
      realAverage (fun z => ∑ k ∈ historyParentCounts t u e, (2 * (p k / dim k)) * ‖A z k‖ ^ 2) := by
    rw [historyRealAverage_sum]
    simp only [historyRealAverage_mul, A, selectedHistoryParentMatrix, selectedHistorySecondMoment]
  have hone := selectedHistorySecondMoment_succ t hR S u he Y
  dsimp only at hone ⊢
  change _ ≤ (∑ k ∈ historyParentCounts t u e, (p k ^ 2 + 2 * (p k / dim k)) *
      selectedHistorySecondMoment t (S.filter fun π => π u = k)
        u.val (historyParentLevel t u e k) Y) + _ at hone
  simp only [add_mul, Finset.sum_add_distrib, add_assoc] at hone
  rw [hsplit, ← historyRealAverage_add] at hone
  refine hone.trans (add_le_add_right ?_ _)
  have hcost := selectedHistory_additiveCost_le_of_fixed_suffix t hR S u he hf τ hS X c hc
  dsimp only at hcost
  simpa only [Finset.sum_add_distrib, add_assoc, A] using hcost

end QG.Scalar.Records
