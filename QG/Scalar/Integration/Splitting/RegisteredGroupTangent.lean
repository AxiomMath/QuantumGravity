import QG.Scalar.Integration.Splitting.RegisteredGroupProduct
import QG.Scalar.Scattering.DatedPackets.FieldTangentLimit

/-! The field derivation acts on bounded positive group products at either time end. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

set_option autoImplicit false

/-- The derivation is asymptotic to a registered sum of single insertions. -/
theorem fieldGroup_derivation_fieldClose {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {r n : ℕ} {d : ℝ}
    {v : Fin n → x.H.E} (hn : 2 ≤ n) (hv : ∀ i, v i ∈ orderedLow S r)
    (hz : ∀ i, orderedCount S 0 (v i) = 0) (hE : ∀ i, boundedEnergy x d (v i))
    {A : Op x.H} (h : FieldDerivation (x := x) S n d A)
    (hLow : ∀ r u, u ∈ orderedLow S r → A u ∈ orderedLow S (r + 1))
    (hZero : ∀ u, orderedCount S 0 (A u) = 0) (out : Bool) :
    (fun t => A (fieldGroup (x := x) S r v t)) ∈ fieldClose out (groupFamilies x) := by
  let w : Fin n → x.H.E := fun i => Complex.I • A (v i)
  let T := fieldTangent (x := x) S (r + 1) v w
  have hInsert (i : Fin n) :
      fieldGroup (x := x) S (r + 1) (Function.update v i (w i)) ∈ groupFamilies x := by
    apply fieldGroup_groupFamilies S hF hn
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact (orderedLow S (r + 1)).smul_mem _ (hLow r (v i) (hv i))
      · rw [Function.update_of_ne hj]
        exact orderedLow_mono S (Nat.le_succ r) (hv j)
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        change orderedCount S 0 (Complex.I • A (v i)) = 0
        rw [map_smul, hZero, smul_zero]
      · rw [Function.update_of_ne hj]
        exact hz j
  have hT : T ∈ groupFamilies x := by
    rw [show T = ∑ i, fieldGroup (x := x) S (r + 1) (Function.update v i (w i)) from by
      funext t
      rw [Finset.sum_apply]
      exact fieldTangent_insertions S (r + 1) v w t]
    exact (groupFamilies x).sum_mem fun i _ => hInsert i
  apply fieldClose_of_sub (fieldClose_base out ((groupFamilies x).smul_mem (-Complex.I) hT))
  have hDefect := ((h r v hv hE).mono_left (times_le_cocompact out)).const_smul Complex.I
  rw [smul_zero] at hDefect
  refine hDefect.congr fun t => ?_
  change Complex.I • (T t - Complex.I • A (fieldGroup (x := x) S (r + 1) v t)) =
    A (fieldGroup (x := x) S r v t) - (-Complex.I) • T t
  rw [fieldGroup_change_bound S r hF (Nat.le_succ r) hv, smul_sub, smul_smul,
    Complex.I_mul_I, neg_one_smul, neg_smul]
  abel

end QG.Scalar.Integration.RegisteredSplitting
