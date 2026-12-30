import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRicciPredicate

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage2ReducedSplit

theorem R_checked_predicate5 : (List.range' 20 4).all R_checked_predicate = true := by
  decide +kernel

end Stage2ReducedSplit

end QG.Scalar.Scattering.RecoilCertificatePolynomial
