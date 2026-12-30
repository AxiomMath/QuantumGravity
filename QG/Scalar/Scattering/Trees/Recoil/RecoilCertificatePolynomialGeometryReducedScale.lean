import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedData

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage2ReducedSplit

private def scale_checked_predicate := limitCheck 5 (checkMode u2 (scaled))
private theorem scale_checked_predicate0 : (List.range' 0 4).all scale_checked_predicate = true := by
  decide +kernel
private theorem scale_checked_predicate1 : (List.range' 4 4).all scale_checked_predicate = true := by
  decide +kernel
private theorem scale_checked_predicate2 : (List.range' 8 4).all scale_checked_predicate = true := by
  decide +kernel
private theorem scale_checked_predicate3 : (List.range' 12 4).all scale_checked_predicate = true := by
  decide +kernel
private theorem scale_checked_predicate4 : (List.range' 16 4).all scale_checked_predicate = true := by
  decide +kernel
private theorem scale_checked_predicate5 : (List.range' 20 4).all scale_checked_predicate = true := by
  decide +kernel
private theorem scale_checked_predicate6 : (List.range' 24 4).all scale_checked_predicate = true := by
  decide +kernel
private theorem scale_checked_predicate7 : (List.range' 28 4).all scale_checked_predicate = true := by
  decide +kernel

private theorem scale_checked : MaskAgree 5 u2 (scaled) :=
  mode_checked (mask_blocks scale_checked_predicate0 scale_checked_predicate1 scale_checked_predicate2 scale_checked_predicate3 scale_checked_predicate4 scale_checked_predicate5 scale_checked_predicate6 scale_checked_predicate7)

theorem scale :
    read u2 = scaleJetByCard (den ^ 2) (read u) := by
  funext A
  simpa only [read, scaled, scaleJetByCard, maskRank, fromMask_maskOf] using
    scale_checked.toSubsets A (card_le_five A)

end Stage2ReducedSplit

end QG.Scalar.Scattering.RecoilCertificatePolynomial
