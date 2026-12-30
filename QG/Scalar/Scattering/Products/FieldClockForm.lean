import QG.Scalar.Scattering.Delay.FieldColumnForward
import QG.Scalar.Scattering.Delay.FieldColumnDual
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits
import QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry

/-! Applied field transport expressed on the weak Cartesian entries. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition

variable {c : Constants} {x : Realized c} {out : Bool}

/-- A weak entry represented by an operator that preserves the split families. -/
def FieldForm (x : Realized c) (out : Bool) (q : x.H.E → x.H.E → ℂ) : Prop :=
  ∃ T : Op x.H, (∀ u v, ⟪v,T u⟫_ℂ = q u v) ∧
    FieldAction out (fieldFamilies x) (fieldFamilies x) T

variable {q r : x.H.E → x.H.E → ℂ}

theorem FieldForm.action (h : FieldForm x out q) {T : Op x.H}
    (he : ∀ u v, ⟪v,T u⟫_ℂ = q u v) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) T := by
  obtain ⟨R,hr,hR⟩ := h
  have ht : T = R := ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun v =>
    (he u v).trans (hr u v).symm
  exact ht ▸ hR

theorem FieldForm.congr (h : FieldForm x out q) (he : ∀ u v, q u v = r u v) :
    FieldForm x out r := by
  rw [← show q = r from funext fun u => funext (he u)]
  exact h

theorem FieldForm.sum {ι : Type*} (s : Finset ι) (f : ι → x.H.E → x.H.E → ℂ)
    (h : ∀ i ∈ s, FieldForm x out (f i)) :
    FieldForm x out (fun u v => ∑ i ∈ s, f i u v) := by
  choose T ht ha using fun i : s => h i i.property
  refine ⟨∑ i, T i, ?_, FieldAction.sum _ _ (fun i _ => ha i)⟩
  intro u v
  simp only [sum_apply, inner_sum, ht]
  exact Finset.sum_attach s (fun i => f i u v)

theorem FieldForm.mul (z : ℂ) (h : FieldForm x out q) :
    FieldForm x out (fun u v => z * q u v) := by
  obtain ⟨T,ht,ha⟩ := h
  exact ⟨z • T, fun u v => by rw [smul_apply, inner_smul_right, ht], ha.smul z⟩

theorem FieldForm.sub (h : FieldForm x out q) (k : FieldForm x out r) :
    FieldForm x out (fun u v => q u v - r u v) := by
  obtain ⟨T,ht,ha⟩ := h
  obtain ⟨U,hu,hb⟩ := k
  exact ⟨T-U, fun u v => by rw [sub_apply, inner_sub_right, ht, hu], ha.sub hb⟩

theorem FieldForm.cut (h : FieldForm x out q) {P : Op x.H}
    (ha : FieldAction out (fieldFamilies x) (fieldFamilies x) P)
    (hb : FieldAction out (fieldFamilies x) (fieldFamilies x) P.adjoint) :
    FieldForm x out (fun u v => q (P u) (P v)) := by
  obtain ⟨T,ht,hT⟩ := h
  refine ⟨P.adjoint * T * P, ?_, (hb.mul hT).mul ha⟩
  intro u v
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right, ht]

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockSlotAbsoluteBound lowerClock_slotBound_of_absolute lowerClock_slotForm
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm

theorem fieldForm_slot (p : Packets x) {m l n : ℕ} (K : KernelRS (2+m) (2+l))
    (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ} (hC : LowerClockSlotAbsoluteBound p K n i j C)
    {U : x.H.E →L[ℂ] LowerClockCartesianL2 m n} {V : x.H.E →L[ℂ] LowerClockCartesianL2 l n}
    (hU : FieldAction out (fieldFamilies x) (fieldPackets c m n) U)
    (hV : FieldAction out (fieldPackets c l n) (fieldFamilies x) V.adjoint) :
    FieldForm x out (fun u v =>
      lowerClock_slotForm p K n i j (lowerClock_slotBound_of_absolute p K n i j hC) (U u) (V v)) := by
  refine ⟨_, ?_, hV.comp ((fieldPackets_slot p K i j hC out).comp hU)⟩
  intro u v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, fieldSlotOperator_inner]

end QG.Scalar.Scattering
