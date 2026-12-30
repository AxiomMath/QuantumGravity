import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedData

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage2ReducedSplit

private def vol_checked_predicate := limitCheck 5 (checkScalar vol (volumeStep half det vol))
private theorem vol_checked_predicate0 : (List.range' 0 4).all vol_checked_predicate = true := by
  decide +kernel
private theorem vol_checked_predicate1 : (List.range' 4 4).all vol_checked_predicate = true := by
  decide +kernel
private theorem vol_checked_predicate2 : (List.range' 8 4).all vol_checked_predicate = true := by
  decide +kernel
private theorem vol_checked_predicate3 : (List.range' 12 4).all vol_checked_predicate = true := by
  decide +kernel
private theorem vol_checked_predicate4 : (List.range' 16 4).all vol_checked_predicate = true := by
  decide +kernel
private theorem vol_checked_predicate5 : (List.range' 20 4).all vol_checked_predicate = true := by
  decide +kernel
private theorem vol_checked_predicate6 : (List.range' 24 4).all vol_checked_predicate = true := by
  decide +kernel
private theorem vol_checked_predicate7 : (List.range' 28 4).all vol_checked_predicate = true := by
  decide +kernel

theorem vol_checked : MaskAgree 5 vol (volumeStep half det vol) :=
  scalar_checked (mask_blocks vol_checked_predicate0 vol_checked_predicate1 vol_checked_predicate2 vol_checked_predicate3 vol_checked_predicate4 vol_checked_predicate5 vol_checked_predicate6 vol_checked_predicate7)

end Stage2ReducedSplit

end QG.Scalar.Scattering.RecoilCertificatePolynomial
