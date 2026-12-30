import QG.Approximation.GramKernels.ColoredShifts

/-! In the separated limit only diagonal stamps survive. Sum the multiplicity before comparing reflected entries. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson


variable {k j r : ℕ} {H : Hilbert} {c : Constants} {C : Continuum c.hbar}
    {L : LabelLists} {V : ActivePlane} {D : Dynamics H c.hbar} {ε : ℝ}

theorem stamp_sum {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I]
    (f h : I × A → I × B → ℂ) :
    (∑ a, ∑ b, f a b * ((if a.1 = b.1 then 1 else 0) * h a b)) =
      ∑ m, ∑ i, ∑ j, f (m,i) (m,j) * h (m,i) (m,j) := by
  simp only [Fintype.sum_prod_type,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp

namespace Expansion.Coordinates

variable {E : Expansion (c := c) V D k} (g : E.Coordinates) (d : Levels k)

def reduced (i t) (w : List Pulse) :=
  ∑ a : g.Place i, ∑ b : g.Place t, conj (g.scalar d i a) * g.scalar d t b *
    ((if a.1 = b.1 then 1 else 0) * samplePair (fullForm c.hbar) (g.point i a) (g.point t b) w)

def part (i t) (w : List Pulse) (m : Mirror) (q : Fin g.rank) (a b) :=
  conj (g.scalar d i ((m,q),a)) * g.scalar d t ((m,q),b) *
    samplePair (fullForm c.hbar) (g.point i ((m,q),a)) (g.point t ((m,q),b)) w

theorem reduced_diagonal (i t) (w : List Pulse) :
    g.reduced d i t w = ∑ m, ∑ q, ∑ a, ∑ b, g.part d i t w m q a b := by
  rw [reduced,stamp_sum (fun a b => conj (g.scalar d i a) * g.scalar d t b)
    (fun a b => samplePair (fullForm c.hbar) (g.point i a) (g.point t b) w),
    Fintype.sum_prod_type]
  rfl

theorem part_sum (i t) (w : List Pulse) (m : Mirror) (a b) :
    (∑ q, g.part d i t w m q a b) = (1/4:ℂ) * m.adjust (d.sign i) (d.sign t) w
      (E.gainAt i t a b * samplePair (fullForm c.hbar) (E.anchor i a) (E.anchor t b)
        (m.change w)) := by
  rw [Expansion.gainAt,← g.gram,Finset.mul_sum,Finset.sum_mul,Mirror.adjust,map_sum,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [part,scalar,point,m.sample,map_mul,map_div₀,map_one,map_ofNat,m.val_conj]
  ring

theorem reduced_eq (i t) (w : List Pulse) :
    g.reduced d i t w = ∑ m : Mirror, (1/4:ℂ) * m.adjust (d.sign i) (d.sign t) w
      (E.answer i t (m.change w)) := by
  rw [g.reduced_diagonal]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm,answer]
  simp only [Mirror.adjust,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => g.part_sum d i t w m a b)

end Expansion.Coordinates
end QG.Approximation
