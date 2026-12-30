import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialAssembly
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialEuler0
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialEuler1
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRows
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialLagrangianReducedSplit

namespace QG.Scalar.Scattering
open ScalarModel RecoilCertificatePolynomial
open scoped Polynomial

/-- Equality of the cleared evaluator and the target polynomial. -/
theorem recoilClearedValue_polynomial :
    recoilClearedValue r half quarter = recoilClearedTarget r quarter :=
  dense_equality_of_stages Stage0.advance Stage1.advance
    (Stage2ReducedSplit.terminal Stage2ReducedSplit.sound Stage2ReducedSplit.scale)

/-- The cleared identity in the rational polynomial ring. -/
theorem recoilClearedValue_ratPolynomial :
    recoilClearedValue (Polynomial.X : ℚ[X]) (Polynomial.C (1 / 2)) (Polynomial.C (1 / 4)) =
      recoilClearedTarget (Polynomial.X : ℚ[X]) (Polynomial.C (1 / 4)) :=
  ratPolynomial_of_dense_equality recoilClearedValue_polynomial

/-- The canonical recoil law for every positive energy and every parameter in
the original recoil interval. -/
theorem recoil_canonical_polynomial (c : Constants) : Recoil c :=
  recoil_of_dense_equality recoilClearedValue_polynomial c

end QG.Scalar.Scattering
