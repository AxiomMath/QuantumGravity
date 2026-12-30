import QG.Scalar.Scattering.Trees.Expansion.FastTreeStageClock
import QG.Scalar.Scattering.Trees.Expansion.FastTreeStageSplit
import QG.Scalar.Scattering.Trees.Expansion.FastTreeStageJoin

/-! A three-tensor output after three vertices from a scalar pair
forces a gain of one tensor at every step. Thus the only contraction
is the join of the two surviving scalar lines. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

variable {c : Constants} {D : RareGapCut} {r t : ℕ → ℝ} {U : ℕ → Sector 2}
    {n m : ℕ} {b : Bool} {i : Spins m} {v : ℕ → Shell m → ℂ}

private def tensors (i : Spins m) : ℕ := ∑ k, if i k = sc then 0 else 1

private theorem tensors_cons (d : Component) (i : Spins m) :
    tensors (Fin.cons d i) = (if d = sc then 0 else 1) + tensors i := by
  unfold tensors
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

private theorem split_count {x y d : Component} (h : fastTreeEven x y d)
    (hi : tensors (Fin.cons d i) ≤ n) :
    tensors (Fin.cons x (Fin.cons y i)) ≤ n+1 ∧
    (tensors (Fin.cons x (Fin.cons y i)) = n+1 →
      tensors (Fin.cons d i) = n ∧
      ((x = sc ∧ y ≠ sc ∧ d = sc) ∨ (x ≠ sc ∧ y = sc ∧ d = sc) ∨
        (x ≠ sc ∧ y ≠ sc ∧ d ≠ sc))) := by
  by_cases hx : x = sc <;> by_cases hy : y = sc <;> by_cases hd : d = sc <;>
    simp [fastTreeEven,tensors_cons,hx,hy,hd] at h hi ⊢ <;> omega

private theorem join_count {x y d : Component} (h : fastTreeEven x y d)
    (hi : tensors (Fin.cons x (Fin.cons y i)) ≤ n) :
    tensors (Fin.cons d i) ≤ n+1 ∧ (tensors (Fin.cons d i) = n+1 →
      tensors (Fin.cons x (Fin.cons y i)) = n ∧ x = sc ∧ y = sc ∧ d ≠ sc) := by
  by_cases hx : x = sc <;> by_cases hy : y = sc <;> by_cases hd : d = sc <;>
    simp [fastTreeEven,tensors_cons,hx,hy,hd] at h hi ⊢ <;> omega

private theorem tight (h : FastTreeBranch c D r t U n b i v) :
    tensors i ≤ n ∧
    (tensors i = n → 3*n + m + 2 ≤ 14 → Nonempty (FastTreeStage c D r t U n b i v)) := by
  induction h with
  | start i hi => exact ⟨by simp [tensors, hi], fun _ _ => FastTreeStage.start i hi⟩
  | @perm n m b i v _ σ ih =>
    have he : tensors (i ∘ σ.symm) = tensors i :=
      Equiv.sum_comp σ.symm (fun k => if i k = sc then (0 : ℕ) else 1)
    refine ⟨he.trans_le ih.1,fun ht hN => ?_⟩
    obtain ⟨T⟩ := ih.2 (he.symm.trans ht) hN
    exact T.perm σ
  | clock _ ih =>
    refine ⟨ih.1,fun ht hN => ?_⟩
    obtain ⟨T⟩ := ih.2 ht hN
    exact T.clock
  | @split n m b i v x y d _ V h ih =>
    obtain ⟨hle,he⟩ := split_count h ih.1
    refine ⟨hle,fun ht hN => ?_⟩
    obtain ⟨ht',hxyz⟩ := he ht
    obtain ⟨T⟩ := ih.2 ht' (by omega)
    exact T.split V (by have := T.size; omega) hxyz
  | @join n m b i v x y d _ V h ih =>
    obtain ⟨hle,he⟩ := join_count h ih.1
    refine ⟨hle,fun ht hN => ?_⟩
    obtain ⟨ht',hx,hy,hd⟩ := he ht
    obtain ⟨T⟩ := ih.2 ht' (by omega)
    exact T.join V (by have := T.size; omega) hx hy hd

/-- The exact iterated formula for each tensor component. -/
theorem FastTreeBranch.flat {i : Spins 3} {v : ℕ → Shell 3 → ℂ}
    (h : FastTreeBranch c D r t U 3 true i v) (hi : ∀ l, i l ≠ sc) :
    FastTreeFlat c D r t U i v := by
  have ht : tensors i = 3 := by simp [tensors,hi]
  obtain ⟨T⟩ := (tight h).2 ht (by decide)
  have hN : T.N = 7 := by have := T.size; omega
  have hS : T.S = ∅ := Finset.card_eq_zero.mp (by have := T.count; omega)
  have htrace := T.trace
  rw [hN,hS] at htrace
  exact ⟨T.H,T.s,T.l,T.d,T.C,T.f,htrace,T.length,T.inj,T.slots,T.zero,
    T.one,T.even,(fun e he ho => (T.mark e he ho).2),T.after rfl,T.eval⟩

end QG.Scalar.Scattering
