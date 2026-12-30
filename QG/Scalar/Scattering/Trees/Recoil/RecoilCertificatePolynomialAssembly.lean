import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialInputs
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialBridge

/-! Assembly of the two certified Euler steps at the polynomial indeterminate. -/
namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilArithmetic
open scoped Polynomial

noncomputable section

private def referenceStage (n : ℕ) : RecoilCertificate.Subset → JetMode C :=
  jetClearedPartialTree den 1 2 half (-1) (read d) (read w) (RecoilInputs.rho r) n

private theorem referenceStage_succ (n : ℕ) :
    referenceStage (n + 1) =
      fun A => den ^ A.card • referenceStage n A + if A.card = n + 2 then
        jetDeDonder half (den ^ (A.card - 1) * read w A)
          (jetEulerAt 1 2 half (-1) (read d) (referenceStage n) A) else 0 := rfl

theorem dense_equality_of_stages
    (advance0 : read u1 = fun A => den ^ A.card • read u0 A + if A.card = 2 then
      jetDeDonder half (den ^ (A.card - 1) * read w A)
        (jetEulerAt 1 2 half (-1) (read d) (read u0) A) else 0)
    (advance1 : read u2 = fun A => den ^ A.card • read u1 A + if A.card = 3 then
      jetDeDonder half (den ^ (A.card - 1) * read w A)
        (jetEulerAt 1 2 half (-1) (read d) (read u1) A) else 0)
    (terminal : jetLagrangianAt 1 2 half (-1) (read d) (read u2) Finset.univ =
      recoilClearedTarget r quarter) :
    recoilClearedValue r half quarter = recoilClearedTarget r quarter := by
  have h0 : referenceStage 0 = read u0 := read_u0.symm
  have h1 : referenceStage 1 = read u1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, referenceStage_succ, h0, ← advance0]
  have h2 : referenceStage 2 = read u2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, referenceStage_succ, h1, ← advance1]
  rw [recoilClearedValue, jetClearedTreeOn_eq _ recoilSlots_toFinset, ← read_d, ← read_w]
  change jetLagrangianAt 1 2 half (-1) (read d) (referenceStage 2) Finset.univ = _
  rw [h2]
  exact terminal

theorem ratPolynomial_of_dense_equality
    (h : recoilClearedValue r half quarter = recoilClearedTarget r quarter) :
    recoilClearedValue (Polynomial.X : ℚ[X]) (Polynomial.C (1 / 2)) (Polynomial.C (1 / 4)) =
      recoilClearedTarget (Polynomial.X : ℚ[X]) (Polynomial.C (1 / 4)) := by
  have hm := congrArg DensePoly.interpretHom h
  simpa only [map_recoilClearedValue, map_recoilClearedTarget, r, half, quarter,
    DensePoly.interpretHom_apply, DensePoly.interpret_variableX, DensePoly.interpret_const] using hm

theorem recoil_of_dense_equality
    (h : recoilClearedValue r half quarter = recoilClearedTarget r quarter)
    (c : Constants) : Recoil c :=
  RecoilCertificate.recoil_of_dense_comparison
    ((DensePoly.checkEq_eq_true _ _).mpr (congrArg DensePoly.interpret h)) c

end

end QG.Scalar.Scattering.RecoilCertificatePolynomial
