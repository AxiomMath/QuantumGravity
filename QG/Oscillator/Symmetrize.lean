import QG.Oscillator.Hermite
import Mathlib.GroupTheory.Perm.Fin

/-! The position-permutation average satisfies the Jordan recursion on monomials. -/

noncomputable section

open MvPolynomial

namespace QG.Oscillator

open ScalarModel

private theorem sum_prod_rotate {A : Type*} [Semiring A] {k : ℕ} (f : Fin (k + 1) → A) :
    (∑ σ : Equiv.Perm (Fin (k + 1)),
      (List.ofFn fun i : Fin k => f (σ i.succ)).prod * f (σ 0)) =
    ∑ σ : Equiv.Perm (Fin (k + 1)), (List.ofFn fun i => f (σ i)).prod := by
  apply Fintype.sum_equiv (Equiv.mulRight (finRotate (k + 1)))
  intro σ
  change _ = (List.ofFn fun i => f ((σ * finRotate (k + 1)) i)).prod
  simp only [Equiv.Perm.mul_apply]
  rw [List.ofFn_succ']
  have hsucc (i : Fin k) : finRotate (k + 1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  simp [hsucc, List.concat_eq_append, List.prod_append]

private theorem sum_product_by_head {A : Type*} [Semiring A] [Module ℂ A] {k : ℕ}
    (f : Fin (k + 1) → A) :
    (∑ σ : Equiv.Perm (Fin (k + 1)), (List.ofFn fun i => f (σ i)).prod) =
      ∑ a : Fin (k + 1), (2 : ℂ)⁻¹ •
        (f a * (∑ τ : Equiv.Perm (Fin k),
          (List.ofFn fun i => f (Equiv.swap 0 a (τ i).succ)).prod) +
        (∑ τ : Equiv.Perm (Fin k),
          (List.ofFn fun i => f (Equiv.swap 0 a (τ i).succ)).prod) * f a) := by
  let s := ∑ σ : Equiv.Perm (Fin (k + 1)), (List.ofFn fun i => f (σ i)).prod
  calc
    s = (2 : ℂ)⁻¹ • (s + s) := by
      rw [← two_smul ℂ s, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    _ = (2 : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin (k + 1)),
        (f (σ 0) * (List.ofFn fun i : Fin k => f (σ i.succ)).prod +
          (List.ofFn fun i : Fin k => f (σ i.succ)).prod * f (σ 0)) := by
      rw [Finset.sum_add_distrib, sum_prod_rotate f]
      simp only [s, List.ofFn_succ, List.prod_cons]
    _ = _ := by
      rw [← Finset.smul_sum]
      congr 1
      let e := Equiv.Perm.decomposeFin (n := k)
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      simp only [e, Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
        Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]

private theorem sum_polyWord_of_jordan {n : ℕ} (hbar : ℝ)
    (W : MvPolynomial (Variable n) ℂ → Module.End ℂ (CorePoly n))
    (hone : W 1 = 1)
    (hstep : ∀ v p, W (X v * p) =
      (2 : ℂ)⁻¹ • (polyOp hbar v * W p + W p * polyOp hbar v))
    (k : ℕ) (v : Fin k → Variable n) :
    (∑ σ : Equiv.Perm (Fin k), polyWord hbar (List.ofFn fun i => v (σ i))) =
      (k.factorial : ℂ) • W (∏ i, X (v i)) := by
  induction k with
  | zero =>
    rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0))]
    simp [polyWord, hone]
  | succ k ih =>
    simp only [polyWord, List.map_ofFn, Function.comp_def]
    rw [sum_product_by_head (fun i => polyOp hbar (v i))]
    have htail (a : Fin (k + 1)) :
        (∑ τ : Equiv.Perm (Fin k),
          (List.ofFn fun i => polyOp hbar (v (Equiv.swap 0 a (τ i).succ))).prod) =
          (k.factorial : ℂ) • W (∏ i : Fin k, X (v (Equiv.swap 0 a i.succ))) := by
      simpa only [polyWord, List.map_ofFn, Function.comp_def] using
        ih (fun i => v (Equiv.swap 0 a i.succ))
    have hprod (a : Fin (k + 1)) :
        (X (v a) : MvPolynomial (Variable n) ℂ) * (∏ i : Fin k, X (v (Equiv.swap 0 a i.succ))) = ∏ i, X (v i) := by
      calc
        _ = ∏ i, (X (v (Equiv.swap 0 a i)) : MvPolynomial (Variable n) ℂ) := by
          rw [Fin.prod_univ_succ, Equiv.swap_apply_left]
        _ = _ := Equiv.prod_comp (Equiv.swap 0 a) (fun i => (X (v i) : MvPolynomial (Variable n) ℂ))
    calc
      _ = ∑ _a : Fin (k + 1), (k.factorial : ℂ) • W (∏ i, X (v i)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [htail a, mul_smul_comm, smul_mul_assoc, ← smul_add, smul_comm, ← hstep, hprod]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
          smul_smul, Nat.factorial_succ, Nat.cast_mul]

/-- A map with the Jordan recursion and the correct unit gives the Weyl average on every word. -/
theorem polyOrder_of_jordan {n : ℕ} (hbar : ℝ)
    (W : MvPolynomial (Variable n) ℂ → Module.End ℂ (CorePoly n))
    (hone : W 1 = 1)
    (hstep : ∀ v p, W (X v * p) =
      (2 : ℂ)⁻¹ • (polyOp hbar v * W p + W p * polyOp hbar v))
    (l : List (Variable n)) :
    polyOrder hbar l = W (l.map X).prod := by
  have hlist : (List.ofFn fun i : Fin l.length => (X l[i] : MvPolynomial (Variable n) ℂ)) =
      l.map X := List.ofFn_getElem_eq_map l X
  rw [polyOrder, sum_polyWord_of_jordan hbar W hone hstep l.length (fun i => l[i]),
    ← List.prod_ofFn, hlist, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero l.length), one_smul]

end QG.Oscillator
