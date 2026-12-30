import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRicciPredicate

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks indices)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage2ReducedSplit

theorem ricci_mask31_row3 :
    indices.all (fun j => decide (R 31 3 j = ricci d Γ 31 3 j)) = true := by
  decide +kernel

end Stage2ReducedSplit

end QG.Scalar.Scattering.RecoilCertificatePolynomial
