import QG.Approximation.Symbols.OrderedList
import QG.Approximation.Symbols.DiagonalSymbol

/-! Parity tests and absence of a species as diagonal substitutions on phase variables. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {n g s : ℕ}

@[simp] theorem Slot.decode_coord (i : Slot g s) : decode i.coord = i :=
  (coordinates g s).left_inv _

@[simp] theorem Slot.coord_decode (i : Variable (g+s)) :
    (decode (g := g) (s := s) i).coord = i :=
  (coordinates g s).right_inv _

def signs (g s : ℕ) (e : Parity) (i : Variable (g+s)) : ℂ :=
  e.sign (Slot.decode (g := g) (s := s) i).field

def keep (g s : ℕ) (q : Bool) (i : Variable (g+s)) : ℂ :=
  if scalarField (Slot.decode (g := g) (s := s) i).field = q then 1 else 0

theorem signs_coord (e : Parity) (i : Slot g s) :
    signs g s e i.coord = (e.sign i.field : ℂ) := by simp [signs]

theorem keep_coord (q : Bool) (i : Slot g s) :
    keep g s q i.coord = if scalarField i.field = q then 1 else 0 := by simp [keep]

theorem sign_square (e : Parity) (i : Variable (g+s)) :
    signs g s e i ^ 2 = 1 := by
  unfold signs Parity.sign
  split <;> norm_num

theorem grid_signs (e : Parity) (z : Grid n g s) :
    ((letters z).map (signs g s e)).prod =
      (-1 : ℂ) ^ (∑ i, if e.changes (z i).field then 1 else 0 : ℕ) := by
  rw [letters,List.map_ofFn,List.prod_ofFn,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply,signs_coord,Parity.sign]
  split <;> simp

theorem grid_keep {q : Bool} {z : Grid n g s} (h : ¬ present z (!q)) :
    ((letters z).map (keep g s q)).prod = 1 := by
  rw [letters,List.map_ofFn,List.prod_ofFn]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Function.comp_apply,keep_coord,ite_eq_left]
  have h' : scalarField (z i).field ≠ !q := fun he => h ⟨i,he⟩
  cases q <;> cases ht : scalarField (z i).field <;> simp_all

theorem marked_of_fixed {z : Grid n g s} (h : ∀ e, ((letters z).map (signs g s e)).prod = 1) :
    marked z := by
  have he (e : Parity) : Even (∑ i, if e.changes (z i).field then 1 else 0 : ℕ) :=
    (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1)).mp
      ((grid_signs e z).symm.trans (h e))
  exact ⟨⟨fun i => (z i).field,he .reversal,he .scalar⟩,fun _ => rfl⟩

theorem marked_of_coeff (P : PhasePoly (g+s)) {m : Variable (g+s) →₀ ℕ}
    (hp : ∀ e, diagonalMap (signs g s e) P = P)
    (h : P.coeff m ≠ 0) {z : Grid n g s} (hz : letters z = m.toMultiset.toList) :
    marked z := by
  apply marked_of_fixed
  intro e
  rw [hz]
  have he := diagonal_coeff (signs g s e) P m
  rw [hp e] at he
  exact mul_left_cancel₀ h (he.symm.trans (mul_one _).symm)

end QG.Approximation
