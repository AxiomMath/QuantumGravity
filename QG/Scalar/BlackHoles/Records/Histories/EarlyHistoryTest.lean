import QG.Scalar.BlackHoles.Records.Histories.HistoryPurityMean
import QG.Scalar.BlackHoles.Records.Histories.LateHistoryBlocks
import QG.Scalar.BlackHoles.Records.Histories.SelectedHistoryBounds

/-! The identical-path contribution cancels in the retained radiation
purity fluctuation about its exact mean. -/

noncomputable section
open scoped Classical ComplexConjugate Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
variable {A : Type*} [Fintype A]

/-- The finite design variance of the radiation reduction of the retained pure
column. The identical-path term cancels and the remainder is explicit. -/
theorem selectedHistoryColumn_frobenius_variance
    (hR : 0 < R) (S : Finset (Path t)) {m : ℕ} (hm : m ≤ t.slots*t.rounds)
    (τ : Path t) (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    {floor : ℕ} (hfloor : 0 < floor) (hF : ∀ π ∈ S, floor ≤ prior t π m)
    (V : Matrix (Fin (D d R s₀)) A ℂ) :
    let T (z : Draw t) := (selectedHistoryColumn t z S m V)ᴴ * selectedHistoryColumn t z S m V
    realAverage (fun z => ‖T z - uniformMatrixAverage T‖ ^ 2) ≤
      (s₀+1 : ℝ) ^ 2 * (4 * matrixTraceNorm (V * Vᴴ) ^ 2 / (D d R floor : ℝ)) * m := by
  let T (z : Draw t) := (selectedHistoryColumn t z S m V)ᴴ * selectedHistoryColumn t z S m V
  let B := (s₀+1 : ℝ) * (4 * matrixTraceNorm (V * Vᴴ) ^ 2 / (D d R floor : ℝ)) * m
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
  apply uniformMatrixAverage_frobenius_variance_le_of_shared_term T
    (selectedHistoryColumn_gram_average_purity t hR S hm τ hS V)
  have hper (e : Fin (s₀+1)) :
      selectedHistorySecondMoment t S m e.val (fun _ => V * Vᴴ) ≤
      (∑ π ∈ S, if prior t π m = e.val then pathLaw t π m ^ 2 * ‖V * Vᴴ‖ ^ 2 else 0) + B := by
    by_cases he : floor ≤ e.val
    · have h := selectedHistorySecondMoment_uncentered t hR hfloor hm S τ hS he
        (Nat.le_of_lt_succ e.isLt) (a := Unit) (fun _ => V * Vᴴ) (fun _ _ => 1)
        (by simp)
      simpa only [Fintype.sum_unique, one_smul, B] using h
    · have hnone (π) (hπ : π ∈ S) : prior t π m ≠ e.val :=
        fun hπ' => he (hπ' ▸ hF π hπ)
      have hzero (z : Draw t) : selectedHistoryMatrix t z S m e.val (fun _ => V * Vᴴ) = 0 := by
        exact Finset.sum_eq_zero fun π hπ => by simp only [selectedHistoryTerm, dite_eq_right (hnone π hπ)]
      have hdiag : (∑ π ∈ S, if prior t π m = e.val then pathLaw t π m ^ 2 * ‖V * Vᴴ‖ ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun π hπ => ite_eq_right (hnone π hπ)
      simp only [selectedHistorySecondMoment, hzero, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
        realAverage_formula, Finset.sum_const_zero, zero_div, hdiag, zero_add]
      exact hB
  have hsum : realAverage (fun z => ‖T z‖ ^ 2) =
      ∑ e : Fin (s₀+1), selectedHistorySecondMoment t S m e.val (fun _ => V * Vᴴ) := by
    simp only [T, selectedHistoryColumn_reduced_purity, selectedHistorySecondMoment,
      realAverage_formula, ← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [hsum]
  refine (Finset.sum_le_sum fun e _ => hper e).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hdiag (π : Path t) :
      (∑ e : Fin (s₀+1), if prior t π m = e.val then pathLaw t π m ^ 2 * ‖V * Vᴴ‖ ^ 2 else 0) =
        pathLaw t π m ^ 2 * ‖V * Vᴴ‖ ^ 2 := by
    let e : Fin (s₀+1) := ⟨prior t π m, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
    · exact ite_eq_left rfl
    · exact fun j _ hj => ite_eq_right (fun h => hj (Fin.ext h.symm))
  simp only [hdiag, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, B]
  ring

/-- Trace-norm mean-square bound on the actual old-register and radiation
support of the retained column. -/
theorem selectedHistoryColumn_trace_variance
    (hR : 0 < R) (S : Finset (Path t)) {m : ℕ} (hm : m ≤ t.slots*t.rounds)
    (τ : Path t) (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    {floor : ℕ} (hfloor : 0 < floor) (hF : ∀ π ∈ S, floor ≤ prior t π m)
    (V : Matrix (Fin (D d R s₀)) A ℂ) :
    let T (z : Draw t) := (selectedHistoryColumn t z S m V)ᴴ * selectedHistoryColumn t z S m V
    realAverage (fun z => matrixTraceNorm (T z - uniformMatrixAverage T) ^ 2) ≤
      ((S.card : ℝ) * Fintype.card A) *
        ((s₀+1 : ℝ) ^ 2 * (4 * matrixTraceNorm (V * Vᴴ) ^ 2 / (D d R floor : ℝ)) * m) := by
  let T (z : Draw t) := (selectedHistoryColumn t z S m V)ᴴ * selectedHistoryColumn t z S m V
  let C := (Fintype.card (↥S × A) : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hpoint (z : Draw t) : matrixTraceNorm (T z - uniformMatrixAverage T) ^ 2 ≤
      C * ‖T z - uniformMatrixAverage T‖ ^ 2 := by
    have h := pow_le_pow_left₀ (matrixTraceNorm_nonneg _)
      (matrixTraceNorm_le_sqrt_card_mul_frobenius (T z - uniformMatrixAverage T)) 2
    rw [mul_pow] at h
    change _ ≤ Real.sqrt C ^ 2 * _ at h
    rwa [Real.sq_sqrt hC] at h
  have havg : realAverage (fun z => matrixTraceNorm (T z - uniformMatrixAverage T) ^ 2) ≤
      C * realAverage (fun z => ‖T z - uniformMatrixAverage T‖ ^ 2) := by
    simp only [realAverage_formula, ← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => hpoint z) (Nat.cast_nonneg _)
  have h := havg.trans (mul_le_mul_of_nonneg_left
    (selectedHistoryColumn_frobenius_variance t hR S hm τ hS hfloor hF V) hC)
  simpa only [C, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, T] using h

end QG.Scalar.Records
