import QG.Scalar.Laboratory.Resets.FiniteResetShift
import QG.Scalar.Laboratory.Resets.FiniteResetShear
import QG.Scalar.Laboratory.Resets.CubicGaussianFinite

/-! The finite projected shear polynomial in the Gaussian Wick basis. -/

noncomputable section
namespace QG.Scalar.Laboratory

open ScalarModel Boson

open private centeredCubic remainingWhite remainingCubic from QG.Scalar.Laboratory.Resets.FiniteResetShift
open private cubicEntry from QG.Scalar.Laboratory.Resets.FiniteResetShear

variable {c : Constants} (A : Shear c) (b : WhiteBasis) {n : ℕ}

private theorem trilinear_assemble (x : Fin n → ℝ) :
    A.A (assemble b x) (assemble b x) (assemble b x) =
      ∑ i, ∑ j, ∑ k, A.A (b i.val) (b j.val) (b k.val) * (x i * x j * x k) := by
  simp only [assemble, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext k
  have he := (A.swap₁ (b k.val) (b j.val) (b i.val)).trans
    ((A.swap₂ (b j.val) (b k.val) (b i.val)).trans (A.swap₁ (b j.val) (b i.val) (b k.val)))
  rw [he]
  ring

private theorem trilinear_trace (x : Fin n → ℝ) :
    (∑ i : Fin n, 3 * A.A (assemble b x) (b i.val) (b i.val)) =
      3 * ∑ j : Fin n, ∑ i : Fin n, A.A (b j.val) (b i.val) (b i.val) * x j := by
  simp only [assemble, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable (B : Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ)

private theorem sum_contract₁ (hs : ∀ i j k, B i j k = B j i k)
    (ht : ∀ i j k, B i j k = B i k j) :
    (∑ i, ∑ j, ∑ k, B i j k * (if i = j then x k else 0)) =
      ∑ i, ∑ j, B i j j * x i := by
  simp only [mul_ite, mul_zero]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j k => if _ = j then B _ j k * x k else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· * x i) ((ht j j i).trans (hs j i j))

private theorem sum_contract₂ (hs : ∀ i j k, B i j k = B j i k) :
    (∑ i, ∑ j, ∑ k, B i j k * (if i = k then x j else 0)) =
      ∑ i, ∑ j, B i j j * x i := by
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· * x i) (hs j i j)

private theorem sum_contract₃ :
    (∑ i, ∑ j, ∑ k, B i j k * (if j = k then x i else 0)) =
      ∑ i, ∑ j, B i j j * x i := by
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem cubic_expansion (hs : ∀ i j k, B i j k = B j i k)
    (ht : ∀ i j k, B i j k = B i k j) :
    (∑ i, ∑ j, ∑ k, B i j k * (x i * x j * x k - (if i = j then x k else 0) -
      (if i = k then x j else 0) - (if j = k then x i else 0))) =
      (∑ i, ∑ j, ∑ k, B i j k * (x i * x j * x k)) -
        3 * ∑ i, ∑ j, B i j j * x i := by
  simp only [mul_sub, Finset.sum_sub_distrib, sum_contract₁ B x hs ht,
    sum_contract₂ B x hs, sum_contract₃ B x]
  ring


private def fullCubic (i j k : Fin n) : ℝ := A.A (b i.val) (b j.val) (b k.val)

private def discardedCubic (m : ℕ) (i j k : Fin n) : ℝ :=
  if i.val < m ∨ j.val < m ∨ k.val < m then 0 else fullCubic A b i j k

private theorem fullCubic_symm : CubicSymmetric (fullCubic A b (n := n)) :=
  ⟨fun i j k => A.swap₁ (b i.val) (b j.val) (b k.val),
    fun i j k => A.swap₂ (b i.val) (b j.val) (b k.val)⟩

private theorem discardedCubic_symm (m : ℕ) : CubicSymmetric (discardedCubic A b m (n := n)) := by
  constructor
  · intro i j k
    simp only [discardedCubic, show (j.val < m ∨ i.val < m ∨ k.val < m) ↔
      (i.val < m ∨ j.val < m ∨ k.val < m) by tauto, (fullCubic_symm A b).1 i j k]
  · intro i j k
    simp only [discardedCubic, show (i.val < m ∨ k.val < m ∨ j.val < m) ↔
      (i.val < m ∨ j.val < m ∨ k.val < m) by tauto, (fullCubic_symm A b).2 i j k]

private theorem discardedCubic_product (m : ℕ) (i j k : Fin n) (x : Fin n → ℝ) :
    fullCubic A b i j k *
        (remainingWhite m x i * remainingWhite m x j * remainingWhite m x k) =
      discardedCubic A b m i j k * (x i * x j * x k) := by
  by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> by_cases hk : k.val < m <;>
    simp [remainingWhite, discardedCubic, hi, hj, hk]

private theorem discardedCubic_trace (m : ℕ) (x : Fin n → ℝ) :
    (∑ i : Fin n, if i.val < m then 0 else
      3 * A.A (assemble b (remainingWhite m x)) (b i.val) (b i.val)) =
        3 * ∑ j, ∑ i, discardedCubic A b m j i i * x j := by
  calc
    _ = ∑ i, ∑ j, 3 * (discardedCubic A b m j i i * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < m
      · simp [hi, discardedCubic]
      · rw [ite_eq_right hi]
        simp only [assemble, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j.val < m <;>
          simp [discardedCubic, fullCubic, remainingWhite, hi, hj, mul_comm (x j)]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]

private theorem wickCubic_sub (C D : Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    wickCubic C x - wickCubic D x = wickCubic (fun i j k => C i j k - D i j k) x := by
  simp only [wickCubic, sub_mul, Finset.sum_sub_distrib]

/-- The projected tensor polynomial has precisely the surviving Wick coefficient
on each ordered tuple. -/
theorem finiteResetCubic_eq_wick (m : ℕ) (x : Fin n → ℝ) :
    finiteResetCubic A b m x =
      wickCubic (fun i j k : Fin n => finiteResetCubicEntry A b m (i.val,j.val,k.val)) x := by
  have hfull : centeredCubic A b x = wickCubic (fullCubic A b) x :=
    (congrArg₂ (· - ·) (trilinear_assemble A b x) (trilinear_trace A b x)).trans
      (cubic_expansion _ x (fullCubic_symm A b).1 (fullCubic_symm A b).2).symm
  have hexpand :
      A.A (assemble b (remainingWhite m x)) (assemble b (remainingWhite m x))
        (assemble b (remainingWhite m x)) =
        ∑ i, ∑ j, ∑ k, discardedCubic A b m i j k * (x i * x j * x k) := by
    refine (trilinear_assemble A b (remainingWhite m x)).trans ?_
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => discardedCubic_product A b m i j k x
  have hrest : remainingCubic A b m x = wickCubic (discardedCubic A b m) x :=
    (congrArg₂ (· - ·) hexpand (discardedCubic_trace A b m x)).trans
      (cubic_expansion _ x (discardedCubic_symm A b m).1 (discardedCubic_symm A b m).2).symm
  have hcoeff (i j k : Fin n) :
      fullCubic A b i j k - discardedCubic A b m i j k =
        finiteResetCubicEntry A b m (i.val,j.val,k.val) := by
    by_cases h : i.val < m ∨ j.val < m ∨ k.val < m <;>
      simp [discardedCubic, fullCubic, finiteResetCubicEntry, cubicEntry, h]
  refine (congrArg₂ (· - ·) hfull hrest).trans ((wickCubic_sub _ _ x).trans ?_)
  exact congrArg (fun B => wickCubic B x) (funext fun i => funext fun j => funext fun k =>
    hcoeff i j k)

end QG.Scalar.Laboratory
