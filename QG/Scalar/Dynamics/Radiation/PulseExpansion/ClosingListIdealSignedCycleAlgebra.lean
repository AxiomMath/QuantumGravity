import QG.Boson.Symbol.PlaneJet
import QG.Boson.WhiteSymbol.Symmetry

/-! Finite sign and momentum reindexing for the cubic plane. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false

private def pulseCycleWord (n : Fin 3) : Fin 3 → Bool :=
  (![true, true, false] : Fin 3 → Bool) ∘ Equiv.addRight n

private def pulseCycleWords : Bool ⊕ (Bool × Fin 3) → (Fin 3 → Bool)
  | .inl b => fun _ => b
  | .inr (false, n) => pulseCycleWord n
  | .inr (true, n) => fun i => !(pulseCycleWord n i)

private theorem pulseCycleWords_split (V : (Fin 3 → Bool) → ℂ) :
    (∑ b, V b) = V (fun _ => false) + V (fun _ => true) +
      (∑ n, V (pulseCycleWord n)) + ∑ n, V (fun i => !(pulseCycleWord n i)) := by
  have h : Function.Bijective pulseCycleWords := by decide
  have he := ((Equiv.ofBijective _ h).sum_comp V).symm
  simp only [Equiv.ofBijective_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    pulseCycleWords] at he
  rw [he]
  ac_rfl

/-- The three simultaneous cyclic rotations of the positive-pair sign word. -/
def pulseCycleCluster (F : Shell 3 → (Fin 3 → Bool) → ℂ) (k : Shell 3) : ℂ :=
  ∑ n : Fin 3, F (k ∘ Equiv.addRight n) (pulseCycleWord n)

private theorem pulseCycle_twist (F : Shell 3 → (Fin 3 → Bool) → ℂ) (k : Shell 3) :
    (∑ n : Fin 3, ∑ m : Fin 3, F (k ∘ Equiv.addRight n) (pulseCycleWord m)) =
      ∑ n : Fin 3, pulseCycleCluster F (k ∘ Equiv.addRight n) := by
  conv_lhs => rw [Finset.sum_comm]
  unfold pulseCycleCluster
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  symm
  calc
    _ = ∑ n : Fin 3, F (k ∘ Equiv.addRight (Equiv.addLeft m n)) (pulseCycleWord m) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      funext i
      simp [Function.comp_apply, add_assoc, add_left_comm]
    _ = _ := Equiv.sum_comp (Equiv.addLeft m)
      (fun n : Fin 3 => F (k ∘ Equiv.addRight n) (pulseCycleWord m))

/-- The cyclic sum of the whole signed density splits into the three
positive-pair terms and the conjugated reflected three negative-pair terms. -/
theorem pulseCycle_shell_sum (F : Shell 3 → (Fin 3 → Bool) → ℂ)
    (hm : ∀ k b, F (-k) (fun i => !(b i)) = conj (F k b))
    (h0 : ∀ k, 0 < momentumRadius k → ∀ b : Bool, F k (fun _ => b) = 0)
    (k : Shell 3) (hk : 0 < momentumRadius k) :
    (∑ n : Fin 3, ∑ b, F (k ∘ Equiv.addRight n) b) =
      (∑ n : Fin 3, pulseCycleCluster F (k ∘ Equiv.addRight n)) +
        conj (∑ n : Fin 3, pulseCycleCluster F ((-k) ∘ Equiv.addRight n)) := by
  have hpos (n : Fin 3) : 0 < momentumRadius (k ∘ Equiv.addRight n) := by
    change 0 < ∑ j, ‖k (Equiv.addRight n j)‖
    rwa [Equiv.sum_comp (Equiv.addRight n) (fun j => ‖k j‖)]
  have hmate (n m : Fin 3) :
      F (k ∘ Equiv.addRight n) (fun i => !(pulseCycleWord m i)) =
        conj (F ((-k) ∘ Equiv.addRight n) (pulseCycleWord m)) := by
    have he : -((-k) ∘ Equiv.addRight n) = k ∘ Equiv.addRight n := by
      funext i
      simp
    rw [← he]
    exact hm ((-k) ∘ Equiv.addRight n) (pulseCycleWord m)
  simp_rw [pulseCycleWords_split, h0 _ (hpos _) false, h0 _ (hpos _) true,
    zero_add, hmate, ← map_sum, Finset.sum_add_distrib, pulseCycle_twist]
  rw [← map_sum, pulseCycle_twist]

end QG.Scalar.Dynamics.Radiation
