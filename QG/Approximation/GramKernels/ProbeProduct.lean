import QG.Approximation.GramKernels.ProbeSmooth

/-! Leibniz on all fields, retaining each displacement in both factors. Each resulting test on either side uses a literal subword. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

namespace Script

variable {ι : Type} {w : Script ι} {i : ι} {u v : Scores ι}

variable [Fintype ι]

theorem distribute (w : Script ι) :
    ∃ (X : Type) (_ : Fintype X) (a b : X → Script ι),
      (∀ x, (a x).Sublist w ∧ (b x).Sublist w) ∧
      ∀ u v : Scores ι, test w (u+v) = ∑ x, test (a x) u * test (b x) v := by
  induction w with
  | nil => exact ⟨Unit, inferInstance, fun _ => [], fun _ => [], fun _ => ⟨.slnil,.slnil⟩,
      by simp [test]⟩
  | cons e w ih =>
    obtain ⟨d,i⟩ := e
    obtain ⟨X,ht,a,b,hab,h⟩ := ih
    have hn (u v : Scores ι) :
        insert i (test w) (u+v) = fun t =>
          ∑ x, insert i (test (a x)) u t * insert i (test (b x)) v t := by
      funext t
      simp only [insert,scale_add,turn_add,h,Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    cases d
    · refine ⟨X,ht,fun x => (false,i) :: a x,fun x => (false,i) :: b x,fun x =>
        ⟨(hab x).1.cons_cons _,(hab x).2.cons_cons _⟩,fun u v => ?_⟩
      rw [test,hn]
      rfl
    let l (x : Bool × X) := if x.1 then (true,i) :: a x.2 else a x.2
    let r (x : Bool × X) := if x.1 then b x.2 else (true,i) :: b x.2
    refine ⟨Bool × X,inferInstance,l,r,?_,fun u v => ?_⟩
    · rintro ⟨d,x⟩
      cases d
      · exact ⟨(hab x).1.cons _,(hab x).2.cons_cons _⟩
      exact ⟨(hab x).1.cons_cons _,(hab x).2.cons _⟩
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (hasDeriv (a x) u i).mul (hasDeriv (b x) v i)
    simp only [Pi.mul_apply] at hd
    rw [test,hn,hd.deriv,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [l,r,↓reduceIte,Bool.false_eq_true,test,insert_zero,Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring

end Script
end QG.Approximation
