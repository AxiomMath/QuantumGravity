import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRicciPredicate

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks indices)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage2ReducedSplit

theorem ricci_mask30 : R_checked_predicate 30 = true := by
  decide +kernel

end Stage2ReducedSplit

end QG.Scalar.Scattering.RecoilCertificatePolynomial
