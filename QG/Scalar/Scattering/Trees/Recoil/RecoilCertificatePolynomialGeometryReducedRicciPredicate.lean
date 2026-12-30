import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedData

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage2ReducedSplit

def R_checked_predicate := limitCheck 5 (checkMatrix R (ricci d Γ))

end Stage2ReducedSplit

end QG.Scalar.Scattering.RecoilCertificatePolynomial
