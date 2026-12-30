import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRicciMask31Row0
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRicciMask31Row1
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRicciMask31Row2
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRicciMask31Row3

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks indices)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage2ReducedSplit

private theorem rank31 : maskRank 31 ≤ 5 := by decide +kernel

theorem ricci_mask31 : R_checked_predicate 31 = true := by
  simp only [R_checked_predicate, limitCheck, ite_eq_left rank31, checkMatrix]
  apply List.all_eq_true.mpr
  intro i _
  fin_cases i
  · exact ricci_mask31_row0
  · exact ricci_mask31_row1
  · exact ricci_mask31_row2
  · exact ricci_mask31_row3

end Stage2ReducedSplit

end QG.Scalar.Scattering.RecoilCertificatePolynomial
