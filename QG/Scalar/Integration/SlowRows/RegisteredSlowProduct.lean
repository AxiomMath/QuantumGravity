import QG.Scalar.Integration.Splitting.RegisteredGroupProduct
import QG.Scalar.Integration.SlowRows.RegisteredSlowDerivation

/-! Each finite product needs three extra places per factor for a
single insertion, and three more for the last join. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

set_option autoImplicit false

/-- Insert the signed three-creator row in each moving factor. -/
theorem SlowJoinRule.product {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {r n L : ℕ} (hL : (r+3)*n+3 ≤ L)
    {v : Fin n → x.H.E} (hn : 2 ≤ n) (hv : ∀ i, v i ∈ orderedLow S r)
    (hz : ∀ i, orderedCount S 0 (v i) = 0)
    {A : Op x.H} (h : SlowJoinRule x S L A)
    (hLow : ∀ r u, u ∈ orderedLow S r → A u ∈ orderedLow S (r + 3))
    (hVac : A S.vac = 0) (hZero : ∀ u, orderedCount S 0 (A u) = 0)
    (hFlight : ∀ t u, A (fieldFlight x t u) = fieldFlight x t (A u)) (out : Bool) :
    (fun t => A (fieldGroup (x := x) S r v t)) ∈ fieldClose out (groupFamilies x) := by
  let w : Fin n → x.H.E := fun i => Complex.I • A (v i)
  let T := fieldTangent (x := x) S (r + 3) v w
  have hInsert (i : Fin n) :
      fieldGroup (x := x) S (r + 3) (Function.update v i (w i)) ∈ groupFamilies x := by
    apply fieldGroup_groupFamilies S hF hn
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact (orderedLow S (r + 3)).smul_mem _ (hLow r (v i) (hv i))
      · rw [Function.update_of_ne hj]
        exact orderedLow_mono S (Nat.le_add_right r 3) (hv j)
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        change orderedCount S 0 (Complex.I • A (v i)) = 0
        rw [map_smul, hZero, smul_zero]
      · rw [Function.update_of_ne hj]
        exact hz j
  have hT : T ∈ groupFamilies x := by
    rw [show T = ∑ i, fieldGroup (x := x) S (r + 3) (Function.update v i (w i)) from by
      funext t
      rw [Finset.sum_apply]
      exact fieldTangent_insertions S (r + 3) v w t]
    exact (groupFamilies x).sum_mem fun i _ => hInsert i
  apply fieldClose_of_sub (fieldClose_base out ((groupFamilies x).smul_mem (-Complex.I) hT))
  have hDefect := ((h.derivation hF hLow hVac hFlight hL v hv).mono_left (times_le_cocompact out)).const_smul Complex.I
  rw [smul_zero] at hDefect
  refine hDefect.congr fun t => ?_
  change Complex.I • (T t - Complex.I • A (fieldGroup (x := x) S (r + 3) v t)) =
    A (fieldGroup (x := x) S r v t) - (-Complex.I) • T t
  rw [fieldGroup_change_bound S r hF (Nat.le_add_right r 3) hv, smul_sub, smul_smul,
    Complex.I_mul_I, neg_one_smul, neg_smul]
  abel

end QG.Scalar.Integration.RegisteredSplitting
