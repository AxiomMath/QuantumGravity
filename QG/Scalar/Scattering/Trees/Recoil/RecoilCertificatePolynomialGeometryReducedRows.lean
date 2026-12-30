import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedScale
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedMetric
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedInverse
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedDet
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedVolume
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedConnection
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedRicciRowsChecked
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedGradient

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage2ReducedSplit

theorem checked : GeometryChecked 5 half d u rows :=
  ⟨g_checked, h_checked, det_checked, vol_checked, Γ_checked, R_checked, T_checked⟩

theorem sound : GeometryCorrect 5 half d u rows := checked.sound

end Stage2ReducedSplit

end QG.Scalar.Scattering.RecoilCertificatePolynomial
