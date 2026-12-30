import QG.Scalar.Dynamics.Radiation.Shifts.ShiftConfined
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftLetters
import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftChain
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletion

/-! Complete a head by the two specified shifts. Both orders use the
same price for the two faces of every summand. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement QG.Witness
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open ContinuousLinearMap

variable {c : Constants} {R : ShiftRows c}

private theorem completion_expansion (D : QG.Scalar.Binding.BindingCompletion.Data completedHilbert)
    (P : Unitary completedHilbert completedHilbert) :
    let J := unitaryOp P
    let K := unitaryOp P.symm
    let F := J * (D.first.toContinuousLinearMap - 1) * K
    let G := J * (D.second.toContinuousLinearMap - 1) * K
    unitaryOp ((P.symm.trans (QG.Scalar.Binding.BindingCompletion.unitary D)).trans P) - 1 =
      J * D.head * K + G + F.adjoint + G * F.adjoint := by
  intro J K F G
  have hJK : J*K = 1 := ContinuousLinearMap.ext P.apply_symm_apply
  have hKJ : K*J = 1 := ContinuousLinearMap.ext P.symm_apply_apply
  have hF : F.adjoint = J * D.first.toContinuousLinearMap.adjoint * K - 1 := by
    have hj : J.adjoint = K := P.adjoint_eq_symm
    have hk : K.adjoint = J := P.symm.adjoint_eq_symm
    simp only [F,← star_eq_adjoint,star_mul,star_sub,star_one,
      show star J = K from hj,show star K = J from hk,
      ← mul_assoc, mul_sub, mul_one, sub_mul,hJK]
  have hG : G = J * D.second.toContinuousLinearMap * K - 1 := by
    unfold G
    rw [mul_sub,mul_one,sub_mul,hJK]
  have hPair : J * D.second.toContinuousLinearMap * K *
      (J * D.first.toContinuousLinearMap.adjoint * K) =
      J * (D.second.toContinuousLinearMap * D.first.toContinuousLinearMap.adjoint) * K := by
    rw [mul_assoc,← mul_assoc K,← mul_assoc K,hKJ,one_mul]
    simp only [mul_assoc]
  change J * (unitaryOp (QG.Scalar.Binding.BindingCompletion.unitary D) * K) - 1 = _
  rw [QG.Scalar.Binding.BindingCompletion.unitaryOp_eq,hF,hG]
  change J * ((D.head + D.second.toContinuousLinearMap * D.first.toContinuousLinearMap.adjoint) *
    K) - 1 = _
  rw [← mul_assoc,mul_add,add_mul,← hPair,sub_mul,mul_sub,one_mul,mul_one]
  abel

private theorem adjoint_expansion (H F G : Op completedHilbert) :
    (H + G + F.adjoint + G * F.adjoint).adjoint =
      H.adjoint + G.adjoint + F + F * G.adjoint := by
  simp only [← star_eq_adjoint,star_add,star_mul,star_star]

/-- Once the three weak sums are enclosed, the unitary and its inverse
enter the repeated-price argument with no assumptions on shift products. -/
theorem Enclosed.completion (hr : R.Enclosed)
    (D : QG.Scalar.Binding.BindingCompletion.Data completedHilbert) (P : Unitary completedHilbert completedHilbert)
    (hh : R.Series (unitaryOp P * D.head * unitaryOp P.symm))
    (hf : R.Series (unitaryOp P * (D.first.toContinuousLinearMap - 1) * unitaryOp P.symm))
    (hg : R.Series (unitaryOp P * (D.second.toContinuousLinearMap - 1) * unitaryOp P.symm)) :
    let X := (P.symm.trans (QG.Scalar.Binding.BindingCompletion.unitary D)).trans P
    R.Letter (fun _ _ => X) ∧ R.Letter (fun _ _ => X.symm) := by
  intro X
  have hx : R.Confined (unitaryOp X - 1) := by
    rw [completion_expansion D P]
    have ht := hf.adjoint.confined hr
    have hu := hg.confined hr
    exact (((hh.confined hr).add hu).add ht).add (hu.mul ht)
  have hi : R.Confined (unitaryOp X.symm - 1) := by
    rw [show unitaryOp X.symm - 1 = (unitaryOp X - 1).adjoint by
      rw [map_sub, show (unitaryOp X).adjoint = unitaryOp X.symm from X.adjoint_eq_symm,
        show (1 : Op completedHilbert).adjoint = 1 from star_one _],
      completion_expansion D P, adjoint_expansion]
    have ht := hf.confined hr
    have hu := hg.adjoint.confined hr
    exact (((hh.adjoint.confined hr).add hu).add ht).add (ht.mul hu)
  exact ⟨hx.change.letter hr.blocks,hi.change.letter hr.blocks⟩

end QG.Scalar.Dynamics.Radiation.ShiftRows
