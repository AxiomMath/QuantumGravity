import QG.Scalar.BlackHoles.Records.Release.OldRegisterEffectsTensor
import QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

/-! Positive ordered-sector tests and their stability under one-leg changes. -/

noncomputable section

open Set
open scoped Classical InnerProductSpace TensorProduct

namespace QG.Scalar.Records.OldRegisterEffects

open private InnerSpace InnerSpace.E tensorPower tensorPoint
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

variable {ι : Type*} {V : InnerSpace}

/-- The ordered product of one-leg operators for one outcome string. -/
def word (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V) :
    (n : ℕ) → (Fin n → ι) → InnerSpace.E (tensorPower V n) →L[ℂ] InnerSpace.E (tensorPower V n)
  | 0, _ => 1
  | n+1, w => TensorProduct.mapL (B (w 0)) (word B n (w ∘ Fin.succ))

/-- Each slot acts on its corresponding one-leg vector. -/
theorem word_tensorPoint (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V)
    (n : ℕ) (w : Fin n → ι) (f : Fin n → InnerSpace.E V) :
    word B n w (tensorPoint n f) = tensorPoint n (fun j => B (w j) (f j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word, tensorPoint, TensorProduct.mapL_tmul, ih, tensorPoint]
    rfl

variable [Fintype ι]

/-- The operator obtained by adding the ordered products selected by the mask. -/
def selectedProduct (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V) (n : ℕ) (mask : Set (Fin n → ι)) :
    InnerSpace.E (tensorPower V n) →L[ℂ] InnerSpace.E (tensorPower V n) :=
  ∑ w, if w ∈ mask then word B n w else 0

@[simp] theorem selectedProduct_zero (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V) (mask : Set (Fin 0 → ι)) :
    selectedProduct B 0 mask = if Fin.elim0 ∈ mask then 1 else 0 := by
  let _ : Unique (Fin 0 → ι) := ⟨⟨Fin.elim0⟩,fun _ => funext (fun i => Fin.elim0 i)⟩
  rw [selectedProduct, Fintype.sum_unique]
  rfl

/-- Split the mask by its first slot, leaving the exact tail mask in each row. -/
theorem selectedProduct_succ (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V) (n : ℕ) (mask : Set (Fin (n+1) → ι)) :
    selectedProduct B (n+1) mask = ∑ i, TensorProduct.mapL (B i)
      (selectedProduct B n {w | Fin.cons i w ∈ mask}) := by
  let e : (ι × (Fin n → ι)) ≃ (Fin (n+1) → ι) := Fin.consEquiv (fun _ => ι)
  calc
    _ = ∑ p : ι × (Fin n → ι), if e p ∈ mask then word B (n+1) (e p) else 0 :=
      (e.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [selectedProduct, mapL_sum_right]
      apply Finset.sum_congr rfl
      intro w _
      change (if Fin.cons i w ∈ mask then word B (n+1) (Fin.cons i w) else 0) =
        TensorProduct.mapL (B i) (if Fin.cons i w ∈ mask then word B n w else 0)
      split <;> simp only [word, Fin.cons_zero, Fin.cons_succ, Function.comp_def,
        TensorProduct.mapL_zero_right]

omit [Fintype ι] in
theorem word_mul (B C : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V) (n : ℕ) (w : Fin n → ι) :
    word (fun i => B i * C i) n w = word B n w * word C n w := by
  induction n with
  | zero => simp only [word, one_mul]
  | succ n ih => simp only [word, ih, TensorProduct.mapL_mul]

omit [Fintype ι] in
theorem word_isSymmetric (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V) (hB : ∀ i, (B i).IsSymmetric)
    (n : ℕ) (w : Fin n → ι) : (word B n w).IsSymmetric := by
  induction n with
  | zero => exact ContinuousLinearMap.isPositive_one.isSymmetric
  | succ n ih => exact mapL_isSymmetric (hB _) (ih _)

/-- The full set of ordered outcomes resolves the sector identity. -/
theorem selectedProduct_univ (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V)
    (hB : PositiveResolution B) (n : ℕ) :
    selectedProduct B n univ = 1 := by
  induction n with
  | zero => simp only [selectedProduct_zero, mem_univ, ite_true]
  | succ n ih =>
    rw [selectedProduct_succ]
    have hm (i : ι) : {w : Fin n → ι | Fin.cons i w ∈ (univ : Set (Fin (n+1) → ι))} = univ := by
      exact ofPred_true
    simp only [hm, ih]
    rw [← mapL_sum_left, hB.total]
    exact TensorProduct.mapL_id_id

theorem selectedProduct_add_compl (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V)
    (n : ℕ) (mask : Set (Fin n → ι)) :
    selectedProduct B n mask + selectedProduct B n maskᶜ = selectedProduct B n univ := by
  simp only [selectedProduct, ← Finset.sum_add_distrib, mem_univ, ite_true, mem_compl_iff]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : w ∈ mask <;> simp [h]

variable [CompleteSpace (InnerSpace.E V)]

omit [Fintype ι] in
theorem word_isPositive (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V) (hB : ∀ i, (B i).IsPositive)
    (n : ℕ) (w : Fin n → ι) : (word B n w).IsPositive := by
  let C (i : ι) := CFC.sqrt (B i)
  have hSq : (fun i => C i * C i) = B := funext fun i =>
    CFC.sqrt_mul_sqrt_self _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hB i))
  have hC (i) : (C i).IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (B i))).isSymmetric
  rw [← hSq, word_mul]
  exact isPositive_mul_self (word_isSymmetric C hC n w)

/-- The masked sector operator is positive on the algebraic ordered tensor power. -/
theorem selectedProduct_isPositive (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V)
    (hB : ∀ i, (B i).IsPositive) (n : ℕ) (mask : Set (Fin n → ι)) :
    (selectedProduct B n mask).IsPositive := by
  apply ContinuousLinearMap.isPositive_sum
  intro w _
  split
  · exact word_isPositive B hB n w
  · exact ContinuousLinearMap.isPositive_zero

/-- The omitted strings resolve the complement of the masked effect. -/
theorem selectedProduct_le_one (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V)
    (hB : PositiveResolution B) (n : ℕ) (mask : Set (Fin n → ι)) :
    selectedProduct B n mask ≤ 1 := by
  apply ContinuousLinearMap.le_def.mpr
  rw [← selectedProduct_univ B hB n, ← selectedProduct_add_compl B n mask, add_sub_cancel_left]
  exact selectedProduct_isPositive B hB.positive n maskᶜ

/-- Any set of retained strings has operator norm at most one. -/
theorem selectedProduct_norm_le_one (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V)
    (hB : PositiveResolution B) (n : ℕ) (mask : Set (Fin n → ι)) :
    ‖selectedProduct B n mask‖ ≤ 1 := by
  induction n with
  | zero =>
    rw [selectedProduct_zero]
    split
    · exact ContinuousLinearMap.norm_id_le
    · rw [norm_zero]
      exact zero_le_one
  | succ n ih =>
    rw [selectedProduct_succ]
    exact row_norm_le B hB _ zero_le_one (fun _ => ih _)

/-- Uniform perturbation of a masked ordered product. Only changed slots
contribute a factor of the number of outcomes. -/
theorem selectedProduct_perturb (B : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V)
    (hB : PositiveResolution B) (D : ι → InnerSpace.E V →L[ℂ] InnerSpace.E V) {δ : ℝ}
    (hδ : 0 ≤ δ) (hD : ∀ i, ‖D i‖ ≤ δ) (n : ℕ) (mask : Set (Fin n → ι)) :
    ‖selectedProduct (fun i => B i + D i) n mask - selectedProduct B n mask‖ ≤
      (1 + (Fintype.card ι : ℝ) * δ)^n - 1 := by
  let rate := 1 + (Fintype.card ι : ℝ) * δ
  have hrate : 1 ≤ rate := le_add_of_nonneg_right (by positivity)
  induction n with
  | zero => simp only [selectedProduct_zero, sub_self, norm_zero, pow_zero, le_refl]
  | succ n ih =>
    let tailMask (i : ι) : Set (Fin n → ι) := {w | Fin.cons i w ∈ mask}
    let P (i : ι) := selectedProduct (fun j => B j + D j) n (tailMask i)
    let Q (i : ι) := selectedProduct B n (tailMask i)
    have hDiff (i) : ‖P i - Q i‖ ≤ rate^n - 1 := ih (tailMask i)
    have hP (i) : ‖P i‖ ≤ rate^n := calc
      _ ≤ ‖P i - Q i‖ + ‖Q i‖ := by
        simpa only [sub_add_cancel] using norm_add_le (P i - Q i) (Q i)
      _ ≤ (rate^n - 1) + 1 :=
        add_le_add (hDiff i) (selectedProduct_norm_le_one B hB n (tailMask i))
      _ = rate^n := sub_add_cancel _ _
    have hSplit (i) : TensorProduct.mapL (B i + D i) (P i) -
        TensorProduct.mapL (B i) (Q i) =
        TensorProduct.mapL (B i) (P i - Q i) + TensorProduct.mapL (D i) (P i) := by
      have h : TensorProduct.mapL (B i) (P i - Q i) =
          TensorProduct.mapL (B i) (P i) - TensorProduct.mapL (B i) (Q i) := by
        rw [eq_sub_iff_add_eq, ← TensorProduct.mapL_add_right, sub_add_cancel]
      rw [TensorProduct.mapL_add_left, h]
      abel
    have hRow : ‖∑ i, TensorProduct.mapL (B i) (P i - Q i)‖ ≤ rate^n - 1 :=
      row_norm_le B hB _ (sub_nonneg.mpr (one_le_pow₀ hrate)) hDiff
    have hChange (i) : ‖TensorProduct.mapL (D i) (P i)‖ ≤ δ * rate^n :=
      (TensorProduct.norm_mapL_le _ _).trans
        (mul_le_mul (hD i) (hP i) (norm_nonneg _) hδ)
    rw [selectedProduct_succ, selectedProduct_succ, ← Finset.sum_sub_distrib]
    change ‖∑ i, (TensorProduct.mapL (B i + D i) (P i) - TensorProduct.mapL (B i) (Q i))‖ ≤
      rate^(n+1) - 1
    simp only [hSplit, Finset.sum_add_distrib]
    calc
      _ ≤ ‖∑ i, TensorProduct.mapL (B i) (P i - Q i)‖ +
          ‖∑ i, TensorProduct.mapL (D i) (P i)‖ :=
        norm_add_le (∑ i, TensorProduct.mapL (B i) (P i - Q i))
          (∑ i, TensorProduct.mapL (D i) (P i))
      _ ≤ (rate^n - 1) + (Fintype.card ι : ℝ) * (δ*rate^n) := by
        apply add_le_add hRow
        refine (norm_sum_le Finset.univ (fun i => TensorProduct.mapL (D i) (P i))).trans ?_
        calc
          _ ≤ ∑ _i : ι, δ*rate^n := Finset.sum_le_sum fun i _ => hChange i
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by rw [pow_succ]; dsimp [rate]; ring

end QG.Scalar.Records.OldRegisterEffects
