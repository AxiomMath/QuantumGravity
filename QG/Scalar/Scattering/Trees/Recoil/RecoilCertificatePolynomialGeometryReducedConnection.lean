import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedData

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage2ReducedSplit

private def Γ_checked_predicate := limitCheck 5 (checkConnection Γ (christoffel half d g h))
private theorem Γ_checked_predicate0 : (List.range' 0 4).all Γ_checked_predicate = true := by
  decide +kernel
private theorem Γ_checked_predicate1 : (List.range' 4 4).all Γ_checked_predicate = true := by
  decide +kernel
private theorem Γ_checked_predicate2 : (List.range' 8 4).all Γ_checked_predicate = true := by
  decide +kernel
private theorem Γ_checked_predicate3 : (List.range' 12 4).all Γ_checked_predicate = true := by
  decide +kernel
private theorem Γ_checked_predicate4 : (List.range' 16 4).all Γ_checked_predicate = true := by
  decide +kernel
private theorem Γ_checked_predicate5 : (List.range' 20 4).all Γ_checked_predicate = true := by
  decide +kernel
private theorem Γ_checked_predicate6 : (List.range' 24 4).all Γ_checked_predicate = true := by
  decide +kernel
private theorem Γ_checked_predicate7 : (List.range' 28 4).all Γ_checked_predicate = true := by
  decide +kernel

theorem Γ_checked : ∀ a i j, MaskAgree 5 (Γ a i j) ((christoffel half d g h) a i j) :=
  connection_checked (mask_blocks Γ_checked_predicate0 Γ_checked_predicate1 Γ_checked_predicate2 Γ_checked_predicate3 Γ_checked_predicate4 Γ_checked_predicate5 Γ_checked_predicate6 Γ_checked_predicate7)

end Stage2ReducedSplit

end QG.Scalar.Scattering.RecoilCertificatePolynomial
