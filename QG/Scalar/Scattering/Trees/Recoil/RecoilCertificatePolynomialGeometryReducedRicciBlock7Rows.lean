import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRicciMask28
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRicciMask29
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRicciMask30
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRicciMask31Checked

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks indices)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage2ReducedSplit

theorem R_checked_predicate7 : (List.range' 28 4).all R_checked_predicate = true := by
  simp only [List.range'_succ, Nat.reduceAdd, List.range'_zero, List.all_cons, List.all_nil,
    ricci_mask28, ricci_mask29, ricci_mask30, ricci_mask31, Bool.and_true]

end Stage2ReducedSplit

end QG.Scalar.Scattering.RecoilCertificatePolynomial
