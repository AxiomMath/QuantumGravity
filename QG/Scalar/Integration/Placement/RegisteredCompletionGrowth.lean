import QG.Scalar.Integration.Placement.RegisteredShiftGrowth
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletion

/-! In the actual completion only the inverse head raises the order.
A later factor fixing that entire head pays for its own growth on
the complementary shifts alone. -/

noncomputable section

open ContinuousLinearMap

namespace QG.Scalar.Integration

open ScalarModel QG.Scalar.Binding.BindingCompletion

set_option autoImplicit false

variable {H : Hilbert}

def ShiftGrowth (A : Spectrum H) (S : Iso H H) : Prop :=
  CutGrowth A S.toContinuousLinearMap 1 ∧ CutGrowth A S.toContinuousLinearMap.adjoint 1

structure CompletionGrowth (A : Spectrum H) (D : Data H) : Prop where
  head : CutGrowth A D.head 1
  rise : CutGrowth A D.head.adjoint (5 / 3)
  first : ShiftGrowth A D.first
  second : ShiftGrowth A D.second

namespace CompletionGrowth

variable {A : Spectrum H} {D : Data H} (h : CompletionGrowth A D)

include h

theorem forward : CutGrowth A (unitaryOp (unitary D)) 1 := by
  rw [unitaryOp_eq]
  exact h.head.add (h.second.1.after h.first.2 zero_le_one)

/-- The estimate uses the inverse on the full Hilbert space. The
entire raised output is fixed before estimating the next factor. -/
theorem inverse_then {T : Op H} (hT : CutGrowth A T (5 / 3))
    (hf : ∀ v, T (D.fixed v) = D.fixed v) :
    CutGrowth A (T * unitaryOp (unitary D).symm) (5 / 3) := by
  let I₁ := D.first.toContinuousLinearMap
  let I₂ := D.second.toContinuousLinearMap
  have hInv : unitaryOp (unitary D).symm = D.head.adjoint + I₁ * I₂.adjoint := by
    rw [show unitaryOp (unitary D).symm = (unitaryOp (unitary D)).adjoint
          from (unitary D).adjoint_eq_symm.symm, unitaryOp_eq]
    change (D.head + I₂ * I₁.adjoint).adjoint = _
    simp only [← star_eq_adjoint, star_add, star_mul, star_star]
  have hr : D.fixed * D.head.adjoint = D.head.adjoint := by
    simpa only [← star_eq_adjoint, star_mul, D.project.isSelfAdjoint.star_eq] using
      congrArg star D.headFixed
  have hfix : T * D.head.adjoint = D.head.adjoint := by
    calc
      _ = T * (D.fixed * D.head.adjoint) := by rw [hr]
      _ = _ := by rw [← mul_assoc, show T * D.fixed = D.fixed from ContinuousLinearMap.ext hf, hr]
  rw [hInv, mul_add, hfix]
  exact h.rise.add (hT.before (h.first.1.after h.second.2 zero_le_one) (by norm_num))

theorem inverse : CutGrowth A (unitaryOp (unitary D).symm) (5 / 3) := by
  simpa only [one_mul] using h.inverse_then ((CutGrowth.one A).mono
    (by norm_num : (1 : ℝ) ≤ 5 / 3)) (fun _ => rfl)

end CompletionGrowth
end QG.Scalar.Integration
