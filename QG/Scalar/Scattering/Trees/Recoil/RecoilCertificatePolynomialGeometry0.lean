import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialInputs

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage0

private def gRows : Data := #[
  #[literal [-1], 0, 0, 0, 0, literal [1], 0, 0, 0, 0, literal [1], 0, 0, 0, 0, literal [1]],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, literal [0, 0, -1, 0, -1, 0, 1, 0, 1], 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 1, 0, 1, 0, -1, 0, -1]],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, literal [0, 0, -1, 0, 3, 0, -3, 0, 1], literal [0, 0, 0, -2, 0, 4, 0, -2], 0, 0, literal [0, 0, 0, -2, 0, 4, 0, -2], literal [0, 0, 0, 0, -4, 0, 4], 0, 0, 0, 0, literal [0, 0, 1, 0, 1, 0, -1, 0, -1]],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, literal [0, 0, -1, 0, 3, 0, -3, 0, 1], literal [0, 0, 0, 2, 0, -4, 0, 2], 0, 0, literal [0, 0, 0, 2, 0, -4, 0, 2], literal [0, 0, 0, 0, -4, 0, 4], 0, 0, 0, 0, literal [0, 0, 1, 0, 1, 0, -1, 0, -1]],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def g := matrixRows gRows

private def hRows : Data := #[
  #[literal [-1], 0, 0, 0, 0, literal [1], 0, 0, 0, 0, literal [1], 0, 0, 0, 0, literal [1]],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, literal [0, 0, 1, 0, 1, 0, -1, 0, -1], 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, -1, 0, -1, 0, 1, 0, 1]],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, literal [0, 0, 1, 0, -3, 0, 3, 0, -1], literal [0, 0, 0, 2, 0, -4, 0, 2], 0, 0, literal [0, 0, 0, 2, 0, -4, 0, 2], literal [0, 0, 0, 0, 4, 0, -4], 0, 0, 0, 0, literal [0, 0, -1, 0, -1, 0, 1, 0, 1]],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, literal [0, 0, 0, 0, 2, 0, -4, 0, -2, 0, 8, 0, -2, 0, -4, 0, 2], literal [0, 0, 0, 0, 0, 2, 0, -2, 0, -4, 0, 4, 0, 2, 0, -2], 0, 0, literal [0, 0, 0, 0, 0, 2, 0, -2, 0, -4, 0, 4, 0, 2, 0, -2], 0, 0, 0, 0, 0, literal [0, 0, 0, 0, 2, 0, 4, 0, -2, 0, -8, 0, -2, 0, 4, 0, 2]],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, literal [0, 0, 1, 0, -3, 0, 3, 0, -1], literal [0, 0, 0, -2, 0, 4, 0, -2], 0, 0, literal [0, 0, 0, -2, 0, 4, 0, -2], literal [0, 0, 0, 0, 4, 0, -4], 0, 0, 0, 0, literal [0, 0, -1, 0, -1, 0, 1, 0, 1]],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, literal [0, 0, 0, 0, 2, 0, -4, 0, -2, 0, 8, 0, -2, 0, -4, 0, 2], literal [0, 0, 0, 0, 0, -2, 0, 2, 0, 4, 0, -4, 0, -2, 0, 2], 0, 0, literal [0, 0, 0, 0, 0, -2, 0, 2, 0, 4, 0, -4, 0, -2, 0, 2], 0, 0, 0, 0, 0, literal [0, 0, 0, 0, 2, 0, 4, 0, -2, 0, -8, 0, -2, 0, 4, 0, 2]],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, literal [0, 0, 0, 0, 2, 0, -20, 0, 62, 0, -88, 0, 62, 0, -20, 0, 2], 0, 0, 0, 0, literal [0, 0, 0, 0, 0, 0, -8, 0, 64, 0, -112, 0, 64, 0, -8], 0, 0, 0, 0, literal [0, 0, 0, 0, 2, 0, 4, 0, -2, 0, -8, 0, -2, 0, 4, 0, 2]],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def h := matrixRows hRows

private def detRows : Data := #[
  #[literal [-1]],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[],
  #[0],
  #[0],
  #[0],
  #[],
  #[literal [0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 2]],
  #[],
  #[],
  #[],
  #[0],
  #[0],
  #[0],
  #[],
  #[literal [0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 2]],
  #[],
  #[],
  #[],
  #[literal [0, 0, 0, 0, 2, 0, -12, 0, 62, 0, -104, 0, 62, 0, -12, 0, 2]],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def det := scalarRows detRows

private def volRows : Data := #[
  #[literal [1]],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[],
  #[0],
  #[0],
  #[0],
  #[],
  #[literal [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1]],
  #[],
  #[],
  #[],
  #[0],
  #[0],
  #[0],
  #[],
  #[literal [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1]],
  #[],
  #[],
  #[],
  #[literal [0, 0, 0, 0, -1, 0, 6, 0, -31, 0, 52, 0, -31, 0, 6, 0, -1]],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def vol := scalarRows volRows

private def ΓRows : Data := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, literal [0, 0, (mkRat (-1) 2), 0, 0, 0, 1, 0, 0, 0, (mkRat (-1) 2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, (mkRat (1) 2), 0, 0, 0, -1, 0, 0, 0, (mkRat (1) 2)], 0, literal [0, 0, (mkRat (-1) 2), 0, 0, 0, 1, 0, 0, 0, (mkRat (-1) 2)], 0, 0, literal [0, 0, (mkRat (-1) 2), 0, 0, 0, 1, 0, 0, 0, (mkRat (-1) 2)], 0, literal [0, 0, (mkRat (1) 2), 0, 0, 0, -1, 0, 0, 0, (mkRat (1) 2)], 0, 0, literal [0, 0, (mkRat (1) 2), 0, 0, 0, -1, 0, 0, 0, (mkRat (1) 2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, (mkRat (-1) 2), 0, 0, 0, 1, 0, 0, 0, (mkRat (-1) 2)], 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, (mkRat (1) 2), 0, 0, 0, -1, 0, 0, 0, (mkRat (1) 2)], 0, 0, 0, literal [0, 0, (mkRat (1) 2), 0, 0, 0, -1, 0, 0, 0, (mkRat (1) 2)], 0, 0, 0, 0, 0, 0, 0, literal [0, 0, (mkRat (-1) 2), 0, 0, 0, 1, 0, 0, 0, (mkRat (-1) 2)], literal [0, 0, (mkRat (1) 2), 0, 0, 0, -1, 0, 0, 0, (mkRat (1) 2)], 0, literal [0, 0, (mkRat (-1) 2), 0, 0, 0, 1, 0, 0, 0, (mkRat (-1) 2)], 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, literal [0, 0, (mkRat (-1) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (1) 4)], literal [0, 0, 0, (mkRat (-1) 2), 0, (mkRat (1) 2), 0, (mkRat (1) 2), 0, (mkRat (-1) 2)], 0, 0, literal [0, 0, 0, (mkRat (-1) 2), 0, (mkRat (1) 2), 0, (mkRat (1) 2), 0, (mkRat (-1) 2)], literal [0, 0, 0, 0, -1, 0, 0, 0, 1], 0, 0, 0, 0, literal [0, 0, (mkRat (1) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-1) 4)], 0, literal [0, 0, (mkRat (-1) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (1) 4)], literal [0, 0, 0, (mkRat (-1) 2), 0, (mkRat (1) 2), 0, (mkRat (1) 2), 0, (mkRat (-1) 2)], 0, literal [0, 0, (mkRat (-1) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (1) 4)], literal [0, 0, 0, (mkRat (1) 2), 0, (mkRat (-3) 2), 0, (mkRat (3) 2), 0, (mkRat (-1) 2)], literal [0, 0, (mkRat (-1) 4), 0, 1, 0, (mkRat (-3) 2), 0, 1, 0, (mkRat (-1) 4)], 0, literal [0, 0, 0, (mkRat (-1) 2), 0, (mkRat (1) 2), 0, (mkRat (1) 2), 0, (mkRat (-1) 2)], literal [0, 0, (mkRat (-1) 4), 0, 1, 0, (mkRat (-3) 2), 0, 1, 0, (mkRat (-1) 4)], literal [0, 0, 0, -1, 0, 1, 0, -1, 0, 1], 0, 0, 0, 0, literal [0, 0, 0, (mkRat (1) 2), 0, (mkRat (1) 2), 0, (mkRat (-1) 2), 0, (mkRat (-1) 2)], 0, literal [0, 0, 0, (mkRat (-1) 2), 0, (mkRat (1) 2), 0, (mkRat (1) 2), 0, (mkRat (-1) 2)], literal [0, 0, 0, 0, -1, 0, 0, 0, 1], 0, literal [0, 0, 0, (mkRat (-1) 2), 0, (mkRat (1) 2), 0, (mkRat (1) 2), 0, (mkRat (-1) 2)], literal [0, 0, (mkRat (1) 4), 0, 1, 0, (mkRat (-5) 2), 0, 1, 0, (mkRat (1) 4)], literal [0, 0, 0, 0, 0, 2, 0, -2], 0, literal [0, 0, 0, 0, -1, 0, 0, 0, 1], literal [0, 0, 0, 0, 0, 2, 0, -2], literal [0, 0, 0, 0, -1, 0, 2, 0, -1], 0, 0, 0, 0, literal [0, 0, (mkRat (-1) 4), 0, 0, 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 4)], 0, 0, 0, literal [0, 0, (mkRat (1) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-1) 4)], 0, 0, 0, literal [0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-1) 2), 0, (mkRat (1) 2), 0, (mkRat (1) 2)], 0, 0, 0, literal [0, 0, (mkRat (1) 4), 0, 0, 0, (mkRat (-1) 2), 0, 0, 0, (mkRat (1) 4)], literal [0, 0, (mkRat (1) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-1) 4)], literal [0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-1) 2), 0, (mkRat (1) 2), 0, (mkRat (1) 2)], literal [0, 0, (mkRat (1) 4), 0, 0, 0, (mkRat (-1) 2), 0, 0, 0, (mkRat (1) 4)], 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 0, 0, (mkRat (-3) 4), 0, (mkRat (7) 4), 0, (mkRat (1) 4), 0, (mkRat (-13) 4), 0, (mkRat (7) 4), 0, (mkRat (5) 4), 0, (mkRat (-5) 4), 0, (mkRat (1) 4)], literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, 0, 0, (mkRat (3) 2), 0, 0, 0, (mkRat (-3) 2), 0, 0, 0, (mkRat (1) 2)], 0, literal [0, 0, 0, 0, (mkRat (-3) 4), 0, (mkRat (7) 4), 0, (mkRat (1) 4), 0, (mkRat (-13) 4), 0, (mkRat (7) 4), 0, (mkRat (5) 4), 0, (mkRat (-5) 4), 0, (mkRat (1) 4)], literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, 1, 0, (mkRat (1) 2), 0, -2, 0, (mkRat (1) 2), 0, 1, 0, (mkRat (-1) 2)], literal [0, 0, 0, 0, (mkRat (1) 4), 0, (mkRat (-3) 4), 0, (mkRat (1) 4), 0, (mkRat (5) 4), 0, (mkRat (-5) 4), 0, (mkRat (-1) 4), 0, (mkRat (3) 4), 0, (mkRat (-1) 4)], 0, literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, 0, 0, (mkRat (3) 2), 0, 0, 0, (mkRat (-3) 2), 0, 0, 0, (mkRat (1) 2)], literal [0, 0, 0, 0, (mkRat (1) 4), 0, (mkRat (-3) 4), 0, (mkRat (1) 4), 0, (mkRat (5) 4), 0, (mkRat (-5) 4), 0, (mkRat (-1) 4), 0, (mkRat (3) 4), 0, (mkRat (-1) 4)], literal [0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1], 0, 0, 0, 0, literal [0, 0, 0, 0, 0, (mkRat (3) 2), 0, -1, 0, (mkRat (-3) 2), 0, 2, 0, (mkRat (-3) 2), 0, -1, 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, 0, -1, 0, 2, 0, 1, 0, -4, 0, 1, 0, 2, 0, -1], 0, 0, literal [0, 0, 0, 0, 0, -1, 0, 2, 0, 1, 0, -4, 0, 1, 0, 2, 0, -1], literal [0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 4, 0, -4, 0, -2, 0, 2], literal [0, 0, 0, 0, 0, 1, 0, -2, 0, -1, 0, 4, 0, -1, 0, -2, 0, 1], 0, 0, literal [0, 0, 0, 0, 0, 1, 0, -2, 0, -1, 0, 4, 0, -1, 0, -2, 0, 1], 0, 0, 0, 0, 0, literal [0, 0, 0, 0, 0, 0, 2, 0, -2, 0, -4, 0, 4, 0, 2, 0, -2], 0, 0, 0, literal [0, 0, 0, 0, (mkRat (-3) 4), 0, (mkRat (-5) 4), 0, (mkRat (5) 4), 0, (mkRat (11) 4), 0, (mkRat (-1) 4), 0, (mkRat (-7) 4), 0, (mkRat (-1) 4), 0, (mkRat (1) 4)], 0, 0, 0, literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, 1, 0, (mkRat (-1) 2), 0, -2, 0, (mkRat (-1) 2), 0, 1, 0, (mkRat (1) 2)], 0, 0, 0, literal [0, 0, 0, 0, (mkRat (1) 4), 0, (mkRat (1) 4), 0, (mkRat (-3) 4), 0, (mkRat (-3) 4), 0, (mkRat (3) 4), 0, (mkRat (3) 4), 0, (mkRat (-1) 4), 0, (mkRat (-1) 4)], literal [0, 0, 0, 0, (mkRat (-3) 4), 0, (mkRat (-5) 4), 0, (mkRat (5) 4), 0, (mkRat (11) 4), 0, (mkRat (-1) 4), 0, (mkRat (-7) 4), 0, (mkRat (-1) 4), 0, (mkRat (1) 4)], literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, 1, 0, (mkRat (-1) 2), 0, -2, 0, (mkRat (-1) 2), 0, 1, 0, (mkRat (1) 2)], literal [0, 0, 0, 0, (mkRat (1) 4), 0, (mkRat (1) 4), 0, (mkRat (-3) 4), 0, (mkRat (-3) 4), 0, (mkRat (3) 4), 0, (mkRat (3) 4), 0, (mkRat (-1) 4), 0, (mkRat (-1) 4)], 0],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, literal [0, 0, (mkRat (-1) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (1) 4)], literal [0, 0, 0, (mkRat (1) 2), 0, (mkRat (-1) 2), 0, (mkRat (-1) 2), 0, (mkRat (1) 2)], 0, 0, literal [0, 0, 0, (mkRat (1) 2), 0, (mkRat (-1) 2), 0, (mkRat (-1) 2), 0, (mkRat (1) 2)], literal [0, 0, 0, 0, -1, 0, 0, 0, 1], 0, 0, 0, 0, literal [0, 0, (mkRat (1) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-1) 4)], 0, literal [0, 0, (mkRat (-1) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (1) 4)], literal [0, 0, 0, (mkRat (1) 2), 0, (mkRat (-1) 2), 0, (mkRat (-1) 2), 0, (mkRat (1) 2)], 0, literal [0, 0, (mkRat (-1) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (1) 4)], literal [0, 0, 0, (mkRat (-1) 2), 0, (mkRat (3) 2), 0, (mkRat (-3) 2), 0, (mkRat (1) 2)], literal [0, 0, (mkRat (-1) 4), 0, 1, 0, (mkRat (-3) 2), 0, 1, 0, (mkRat (-1) 4)], 0, literal [0, 0, 0, (mkRat (1) 2), 0, (mkRat (-1) 2), 0, (mkRat (-1) 2), 0, (mkRat (1) 2)], literal [0, 0, (mkRat (-1) 4), 0, 1, 0, (mkRat (-3) 2), 0, 1, 0, (mkRat (-1) 4)], literal [0, 0, 0, 1, 0, -1, 0, 1, 0, -1], 0, 0, 0, 0, literal [0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-1) 2), 0, (mkRat (1) 2), 0, (mkRat (1) 2)], 0, literal [0, 0, 0, (mkRat (1) 2), 0, (mkRat (-1) 2), 0, (mkRat (-1) 2), 0, (mkRat (1) 2)], literal [0, 0, 0, 0, -1, 0, 0, 0, 1], 0, literal [0, 0, 0, (mkRat (1) 2), 0, (mkRat (-1) 2), 0, (mkRat (-1) 2), 0, (mkRat (1) 2)], literal [0, 0, (mkRat (1) 4), 0, 1, 0, (mkRat (-5) 2), 0, 1, 0, (mkRat (1) 4)], literal [0, 0, 0, 0, 0, -2, 0, 2], 0, literal [0, 0, 0, 0, -1, 0, 0, 0, 1], literal [0, 0, 0, 0, 0, -2, 0, 2], literal [0, 0, 0, 0, -1, 0, 2, 0, -1], 0, 0, 0, 0, literal [0, 0, (mkRat (-1) 4), 0, 0, 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 4)], 0, 0, 0, literal [0, 0, (mkRat (1) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-1) 4)], 0, 0, 0, literal [0, 0, 0, (mkRat (1) 2), 0, (mkRat (1) 2), 0, (mkRat (-1) 2), 0, (mkRat (-1) 2)], 0, 0, 0, literal [0, 0, (mkRat (1) 4), 0, 0, 0, (mkRat (-1) 2), 0, 0, 0, (mkRat (1) 4)], literal [0, 0, (mkRat (1) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-1) 4)], literal [0, 0, 0, (mkRat (1) 2), 0, (mkRat (1) 2), 0, (mkRat (-1) 2), 0, (mkRat (-1) 2)], literal [0, 0, (mkRat (1) 4), 0, 0, 0, (mkRat (-1) 2), 0, 0, 0, (mkRat (1) 4)], 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 0, 0, (mkRat (-3) 4), 0, (mkRat (7) 4), 0, (mkRat (1) 4), 0, (mkRat (-13) 4), 0, (mkRat (7) 4), 0, (mkRat (5) 4), 0, (mkRat (-5) 4), 0, (mkRat (1) 4)], literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-3) 2), 0, 0, 0, (mkRat (3) 2), 0, 0, 0, (mkRat (-1) 2)], 0, literal [0, 0, 0, 0, (mkRat (-3) 4), 0, (mkRat (7) 4), 0, (mkRat (1) 4), 0, (mkRat (-13) 4), 0, (mkRat (7) 4), 0, (mkRat (5) 4), 0, (mkRat (-5) 4), 0, (mkRat (1) 4)], literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, -1, 0, (mkRat (-1) 2), 0, 2, 0, (mkRat (-1) 2), 0, -1, 0, (mkRat (1) 2)], literal [0, 0, 0, 0, (mkRat (1) 4), 0, (mkRat (-3) 4), 0, (mkRat (1) 4), 0, (mkRat (5) 4), 0, (mkRat (-5) 4), 0, (mkRat (-1) 4), 0, (mkRat (3) 4), 0, (mkRat (-1) 4)], 0, literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-3) 2), 0, 0, 0, (mkRat (3) 2), 0, 0, 0, (mkRat (-1) 2)], literal [0, 0, 0, 0, (mkRat (1) 4), 0, (mkRat (-3) 4), 0, (mkRat (1) 4), 0, (mkRat (5) 4), 0, (mkRat (-5) 4), 0, (mkRat (-1) 4), 0, (mkRat (3) 4), 0, (mkRat (-1) 4)], literal [0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1], 0, 0, 0, 0, literal [0, 0, 0, 0, 0, (mkRat (-3) 2), 0, 1, 0, (mkRat (3) 2), 0, -2, 0, (mkRat (3) 2), 0, 1, 0, (mkRat (-3) 2)], 0, literal [0, 0, 0, 0, 0, 1, 0, -2, 0, -1, 0, 4, 0, -1, 0, -2, 0, 1], 0, 0, literal [0, 0, 0, 0, 0, 1, 0, -2, 0, -1, 0, 4, 0, -1, 0, -2, 0, 1], literal [0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 4, 0, -4, 0, -2, 0, 2], literal [0, 0, 0, 0, 0, -1, 0, 2, 0, 1, 0, -4, 0, 1, 0, 2, 0, -1], 0, 0, literal [0, 0, 0, 0, 0, -1, 0, 2, 0, 1, 0, -4, 0, 1, 0, 2, 0, -1], 0, 0, 0, 0, 0, literal [0, 0, 0, 0, 0, 0, 2, 0, -2, 0, -4, 0, 4, 0, 2, 0, -2], 0, 0, 0, literal [0, 0, 0, 0, (mkRat (-3) 4), 0, (mkRat (-5) 4), 0, (mkRat (5) 4), 0, (mkRat (11) 4), 0, (mkRat (-1) 4), 0, (mkRat (-7) 4), 0, (mkRat (-1) 4), 0, (mkRat (1) 4)], 0, 0, 0, literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, -1, 0, (mkRat (1) 2), 0, 2, 0, (mkRat (1) 2), 0, -1, 0, (mkRat (-1) 2)], 0, 0, 0, literal [0, 0, 0, 0, (mkRat (1) 4), 0, (mkRat (1) 4), 0, (mkRat (-3) 4), 0, (mkRat (-3) 4), 0, (mkRat (3) 4), 0, (mkRat (3) 4), 0, (mkRat (-1) 4), 0, (mkRat (-1) 4)], literal [0, 0, 0, 0, (mkRat (-3) 4), 0, (mkRat (-5) 4), 0, (mkRat (5) 4), 0, (mkRat (11) 4), 0, (mkRat (-1) 4), 0, (mkRat (-7) 4), 0, (mkRat (-1) 4), 0, (mkRat (1) 4)], literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, -1, 0, (mkRat (1) 2), 0, 2, 0, (mkRat (1) 2), 0, -1, 0, (mkRat (-1) 2)], literal [0, 0, 0, 0, (mkRat (1) 4), 0, (mkRat (1) 4), 0, (mkRat (-3) 4), 0, (mkRat (-3) 4), 0, (mkRat (3) 4), 0, (mkRat (3) 4), 0, (mkRat (-1) 4), 0, (mkRat (-1) 4)], 0],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (9) 2), 0, (mkRat (-21) 2), 0, (mkRat (13) 2), 0, (mkRat (13) 2), 0, (mkRat (-21) 2), 0, (mkRat (9) 2), 0, (mkRat (-1) 2)], 0, 0, literal [0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (9) 2), 0, (mkRat (-21) 2), 0, (mkRat (13) 2), 0, (mkRat (13) 2), 0, (mkRat (-21) 2), 0, (mkRat (9) 2), 0, (mkRat (-1) 2)], 0, literal [0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (7) 2), 0, (mkRat (-37) 2), 0, (mkRat (83) 2), 0, (mkRat (-83) 2), 0, (mkRat (37) 2), 0, (mkRat (-7) 2), 0, (mkRat (1) 2)], 0, 0, literal [0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (7) 2), 0, (mkRat (-37) 2), 0, (mkRat (83) 2), 0, (mkRat (-83) 2), 0, (mkRat (37) 2), 0, (mkRat (-7) 2), 0, (mkRat (1) 2)], 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 0, 0, 0, 0, 2, 0, -14, 0, 12, 0, 12, 0, -14, 0, 2], 0, 0, literal [0, 0, 0, 0, 0, 0, 0, 0, 16, 0, -48, 0, 48, 0, -16], 0, 0, literal [0, 0, 0, 0, 0, 0, 2, 0, -14, 0, 12, 0, 12, 0, -14, 0, 2], 0, literal [0, 0, 0, 0, 0, 0, 4, 0, -20, 0, 40, 0, -40, 0, 20, 0, -4], 0, 0, 0, 0, literal [0, 0, 0, 0, 0, 0, -4, 0, 4, 0, 8, 0, -8, 0, -4, 0, 4], 0, 0, 0, literal [0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-3) 2), 0, (mkRat (-1) 2), 0, (mkRat (5) 2), 0, (mkRat (5) 2), 0, (mkRat (-1) 2), 0, (mkRat (-3) 2), 0, (mkRat (-1) 2)], 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-1) 2), 0, (mkRat (3) 2), 0, (mkRat (3) 2), 0, (mkRat (-3) 2), 0, (mkRat (-3) 2), 0, (mkRat (1) 2), 0, (mkRat (1) 2)], literal [0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-3) 2), 0, (mkRat (-1) 2), 0, (mkRat (5) 2), 0, (mkRat (5) 2), 0, (mkRat (-1) 2), 0, (mkRat (-3) 2), 0, (mkRat (-1) 2)], 0, literal [0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (-1) 2), 0, (mkRat (3) 2), 0, (mkRat (3) 2), 0, (mkRat (-3) 2), 0, (mkRat (-3) 2), 0, (mkRat (1) 2), 0, (mkRat (1) 2)], 0],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def Γ := connectionRows ΓRows

private def RRows : Data := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (-7) 4), 0, (mkRat (3) 2), 0, 1, 0, (mkRat (-3) 2), 0, (mkRat (5) 2), 0, (mkRat (-3) 2), 0, -1, 0, (mkRat (3) 2), 0, (mkRat (-3) 4)], literal [0, 0, 0, 0, 0, (mkRat (-1) 4), 0, (mkRat (13) 4), 0, (mkRat (-5) 4), 0, (mkRat (-23) 4), 0, (mkRat (13) 4), 0, (mkRat (7) 4), 0, (mkRat (-7) 4), 0, (mkRat (3) 4)], literal [0, 0, 0, 0, (mkRat (3) 4), 0, -2, 0, 0, 0, 3, 0, (mkRat (-3) 2), 0, 0, 0, 0, 0, -1, 0, (mkRat (3) 4)], 0, literal [0, 0, 0, 0, 0, (mkRat (-1) 4), 0, (mkRat (13) 4), 0, (mkRat (-5) 4), 0, (mkRat (-23) 4), 0, (mkRat (13) 4), 0, (mkRat (7) 4), 0, (mkRat (-7) 4), 0, (mkRat (3) 4)], literal [0, 0, 0, 0, 1, 0, (mkRat (-7) 2), 0, 0, 0, (mkRat (11) 2), 0, -3, 0, (mkRat (-1) 2), 0, 2, 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, 0, (mkRat (7) 4), 0, (mkRat (-9) 4), 0, (mkRat (-9) 4), 0, (mkRat (15) 4), 0, (mkRat (-3) 4), 0, (mkRat (-3) 4), 0, (mkRat (5) 4), 0, (mkRat (-3) 4)], 0, literal [0, 0, 0, 0, (mkRat (3) 4), 0, -2, 0, 0, 0, 3, 0, (mkRat (-3) 2), 0, 0, 0, 0, 0, -1, 0, (mkRat (3) 4)], literal [0, 0, 0, 0, 0, (mkRat (7) 4), 0, (mkRat (-9) 4), 0, (mkRat (-9) 4), 0, (mkRat (15) 4), 0, (mkRat (-3) 4), 0, (mkRat (-3) 4), 0, (mkRat (5) 4), 0, (mkRat (-3) 4)], literal [0, 0, 0, 0, (mkRat (-3) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (3) 2), 0, (mkRat (-1) 2), 0, 0, 0, (mkRat (1) 2), 0, (mkRat (-3) 4)], 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, (mkRat (7) 2), 0, -6, 0, (mkRat (-11) 2), 0, 9, 0, (mkRat (1) 2), 0, -4, 0, (mkRat (3) 2)]],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (-7) 4), 0, (mkRat (3) 2), 0, 1, 0, (mkRat (-3) 2), 0, (mkRat (5) 2), 0, (mkRat (-3) 2), 0, -1, 0, (mkRat (3) 2), 0, (mkRat (-3) 4)], literal [0, 0, 0, 0, 0, (mkRat (1) 4), 0, (mkRat (-13) 4), 0, (mkRat (5) 4), 0, (mkRat (23) 4), 0, (mkRat (-13) 4), 0, (mkRat (-7) 4), 0, (mkRat (7) 4), 0, (mkRat (-3) 4)], literal [0, 0, 0, 0, (mkRat (3) 4), 0, -2, 0, 0, 0, 3, 0, (mkRat (-3) 2), 0, 0, 0, 0, 0, -1, 0, (mkRat (3) 4)], 0, literal [0, 0, 0, 0, 0, (mkRat (1) 4), 0, (mkRat (-13) 4), 0, (mkRat (5) 4), 0, (mkRat (23) 4), 0, (mkRat (-13) 4), 0, (mkRat (-7) 4), 0, (mkRat (7) 4), 0, (mkRat (-3) 4)], literal [0, 0, 0, 0, 1, 0, (mkRat (-7) 2), 0, 0, 0, (mkRat (11) 2), 0, -3, 0, (mkRat (-1) 2), 0, 2, 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, 0, (mkRat (-7) 4), 0, (mkRat (9) 4), 0, (mkRat (9) 4), 0, (mkRat (-15) 4), 0, (mkRat (3) 4), 0, (mkRat (3) 4), 0, (mkRat (-5) 4), 0, (mkRat (3) 4)], 0, literal [0, 0, 0, 0, (mkRat (3) 4), 0, -2, 0, 0, 0, 3, 0, (mkRat (-3) 2), 0, 0, 0, 0, 0, -1, 0, (mkRat (3) 4)], literal [0, 0, 0, 0, 0, (mkRat (-7) 4), 0, (mkRat (9) 4), 0, (mkRat (9) 4), 0, (mkRat (-15) 4), 0, (mkRat (3) 4), 0, (mkRat (3) 4), 0, (mkRat (-5) 4), 0, (mkRat (3) 4)], literal [0, 0, 0, 0, (mkRat (-3) 4), 0, (mkRat (1) 2), 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (3) 2), 0, (mkRat (-1) 2), 0, 0, 0, (mkRat (1) 2), 0, (mkRat (-3) 4)], 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, (mkRat (7) 2), 0, -6, 0, (mkRat (-11) 2), 0, 9, 0, (mkRat (1) 2), 0, -4, 0, (mkRat (3) 2)]],
  #[],
  #[],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (-3) 4), 0, 3, 0, -15, 0, -3, 0, (mkRat (63) 2), 0, -3, 0, -15, 0, 3, 0, (mkRat (-3) 4)], 0, literal [0, 0, 0, 0, (mkRat (-3) 4), 0, (mkRat (5) 2), 0, (mkRat (-13) 2), 0, (mkRat (17) 2), 0, 0, 0, (mkRat (-17) 2), 0, (mkRat (13) 2), 0, (mkRat (-5) 2), 0, (mkRat (3) 4)], 0, 0, literal [0, 0, 0, 0, 0, 0, -3, 0, -6, 0, 35, 0, -52, 0, 35, 0, -6, 0, -3], 0, 0, literal [0, 0, 0, 0, (mkRat (-3) 4), 0, (mkRat (5) 2), 0, (mkRat (-13) 2), 0, (mkRat (17) 2), 0, 0, 0, (mkRat (-17) 2), 0, (mkRat (13) 2), 0, (mkRat (-5) 2), 0, (mkRat (3) 4)], 0, literal [0, 0, 0, 0, (mkRat (-3) 4), 0, 2, 0, -1, 0, 30, 0, (mkRat (-121) 2), 0, 30, 0, -1, 0, 2, 0, (mkRat (-3) 4)], 0, 0, 0, 0, literal [0, 0, 0, 0, 0, 0, 6, 0, -4, 0, -6, 0, 8, 0, -6, 0, -4, 0, 6]],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def R := matrixRows RRows

private def TRows : Data := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[literal [0, 0, 0, 0, -2, 0, -4, 0, 2, 0, 8, 0, 2, 0, -4, 0, -2], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 0, 0, 2, 0, 4, 0, -2, 0, -8, 0, -2, 0, 4, 0, 2]],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def T := matrixRows TRows

def rows : GeometryRows C := ⟨g, h, det, vol, Γ, R, T⟩

private def g_checked_predicate := limitCheck 2 (checkMatrix g (metricStep u0))
private theorem g_checked_predicate0 : (List.range' 0 4).all g_checked_predicate = true := by
  decide +kernel
private theorem g_checked_predicate1 : (List.range' 4 4).all g_checked_predicate = true := by
  decide +kernel
private theorem g_checked_predicate2 : (List.range' 8 4).all g_checked_predicate = true := by
  decide +kernel
private theorem g_checked_predicate3 : (List.range' 12 4).all g_checked_predicate = true := by
  decide +kernel
private theorem g_checked_predicate4 : (List.range' 16 4).all g_checked_predicate = true := by
  decide +kernel
private theorem g_checked_predicate5 : (List.range' 20 4).all g_checked_predicate = true := by
  decide +kernel
private theorem g_checked_predicate6 : (List.range' 24 4).all g_checked_predicate = true := by
  decide +kernel
private theorem g_checked_predicate7 : (List.range' 28 4).all g_checked_predicate = true := by
  decide +kernel

private theorem g_checked : MaskAgree 2 g (metricStep u0) :=
  matrix_checked (mask_blocks g_checked_predicate0 g_checked_predicate1 g_checked_predicate2 g_checked_predicate3 g_checked_predicate4 g_checked_predicate5 g_checked_predicate6 g_checked_predicate7)

private def h_checked_predicate := limitCheck 2 (checkMatrix h (inverseStep g h))
private theorem h_checked_predicate0 : (List.range' 0 4).all h_checked_predicate = true := by
  decide +kernel
private theorem h_checked_predicate1 : (List.range' 4 4).all h_checked_predicate = true := by
  decide +kernel
private theorem h_checked_predicate2 : (List.range' 8 4).all h_checked_predicate = true := by
  decide +kernel
private theorem h_checked_predicate3 : (List.range' 12 4).all h_checked_predicate = true := by
  decide +kernel
private theorem h_checked_predicate4 : (List.range' 16 4).all h_checked_predicate = true := by
  decide +kernel
private theorem h_checked_predicate5 : (List.range' 20 4).all h_checked_predicate = true := by
  decide +kernel
private theorem h_checked_predicate6 : (List.range' 24 4).all h_checked_predicate = true := by
  decide +kernel
private theorem h_checked_predicate7 : (List.range' 28 4).all h_checked_predicate = true := by
  decide +kernel

private theorem h_checked : MaskAgree 2 h (inverseStep g h) :=
  matrix_checked (mask_blocks h_checked_predicate0 h_checked_predicate1 h_checked_predicate2 h_checked_predicate3 h_checked_predicate4 h_checked_predicate5 h_checked_predicate6 h_checked_predicate7)

private def det_checked_predicate := limitCheck 2 (checkScalar det (determinant g))
private theorem det_checked_predicate0 : (List.range' 0 4).all det_checked_predicate = true := by
  decide +kernel
private theorem det_checked_predicate1 : (List.range' 4 4).all det_checked_predicate = true := by
  decide +kernel
private theorem det_checked_predicate2 : (List.range' 8 4).all det_checked_predicate = true := by
  decide +kernel
private theorem det_checked_predicate3 : (List.range' 12 4).all det_checked_predicate = true := by
  decide +kernel
private theorem det_checked_predicate4 : (List.range' 16 4).all det_checked_predicate = true := by
  decide +kernel
private theorem det_checked_predicate5 : (List.range' 20 4).all det_checked_predicate = true := by
  decide +kernel
private theorem det_checked_predicate6 : (List.range' 24 4).all det_checked_predicate = true := by
  decide +kernel
private theorem det_checked_predicate7 : (List.range' 28 4).all det_checked_predicate = true := by
  decide +kernel

private theorem det_checked : MaskAgree 2 det (determinant g) :=
  scalar_checked (mask_blocks det_checked_predicate0 det_checked_predicate1 det_checked_predicate2 det_checked_predicate3 det_checked_predicate4 det_checked_predicate5 det_checked_predicate6 det_checked_predicate7)

private def vol_checked_predicate := limitCheck 2 (checkScalar vol (volumeStep half det vol))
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

private theorem vol_checked : MaskAgree 2 vol (volumeStep half det vol) :=
  scalar_checked (mask_blocks vol_checked_predicate0 vol_checked_predicate1 vol_checked_predicate2 vol_checked_predicate3 vol_checked_predicate4 vol_checked_predicate5 vol_checked_predicate6 vol_checked_predicate7)

private def Γ_checked_predicate := limitCheck 2 (checkConnection Γ (christoffel half d g h))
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

private theorem Γ_checked : ∀ a i j, MaskAgree 2 (Γ a i j) ((christoffel half d g h) a i j) :=
  connection_checked (mask_blocks Γ_checked_predicate0 Γ_checked_predicate1 Γ_checked_predicate2 Γ_checked_predicate3 Γ_checked_predicate4 Γ_checked_predicate5 Γ_checked_predicate6 Γ_checked_predicate7)

private def R_checked_predicate := limitCheck 2 (checkMatrix R (ricci d Γ))
private theorem R_checked_predicate0 : (List.range' 0 4).all R_checked_predicate = true := by
  decide +kernel
private theorem R_checked_predicate1 : (List.range' 4 4).all R_checked_predicate = true := by
  decide +kernel
private theorem R_checked_predicate2 : (List.range' 8 4).all R_checked_predicate = true := by
  decide +kernel
private theorem R_checked_predicate3 : (List.range' 12 4).all R_checked_predicate = true := by
  decide +kernel
private theorem R_checked_predicate4 : (List.range' 16 4).all R_checked_predicate = true := by
  decide +kernel
private theorem R_checked_predicate5 : (List.range' 20 4).all R_checked_predicate = true := by
  decide +kernel
private theorem R_checked_predicate6 : (List.range' 24 4).all R_checked_predicate = true := by
  decide +kernel
private theorem R_checked_predicate7 : (List.range' 28 4).all R_checked_predicate = true := by
  decide +kernel

private theorem R_checked : MaskAgree 2 R (ricci d Γ) :=
  matrix_checked (mask_blocks R_checked_predicate0 R_checked_predicate1 R_checked_predicate2 R_checked_predicate3 R_checked_predicate4 R_checked_predicate5 R_checked_predicate6 R_checked_predicate7)

private def T_checked_predicate := limitCheck 2 (checkMatrix T (grad d (fun m => (u0 m).2)))
private theorem T_checked_predicate0 : (List.range' 0 4).all T_checked_predicate = true := by
  decide +kernel
private theorem T_checked_predicate1 : (List.range' 4 4).all T_checked_predicate = true := by
  decide +kernel
private theorem T_checked_predicate2 : (List.range' 8 4).all T_checked_predicate = true := by
  decide +kernel
private theorem T_checked_predicate3 : (List.range' 12 4).all T_checked_predicate = true := by
  decide +kernel
private theorem T_checked_predicate4 : (List.range' 16 4).all T_checked_predicate = true := by
  decide +kernel
private theorem T_checked_predicate5 : (List.range' 20 4).all T_checked_predicate = true := by
  decide +kernel
private theorem T_checked_predicate6 : (List.range' 24 4).all T_checked_predicate = true := by
  decide +kernel
private theorem T_checked_predicate7 : (List.range' 28 4).all T_checked_predicate = true := by
  decide +kernel

private theorem T_checked : MaskAgree 2 T (grad d (fun m => (u0 m).2)) :=
  matrix_checked (mask_blocks T_checked_predicate0 T_checked_predicate1 T_checked_predicate2 T_checked_predicate3 T_checked_predicate4 T_checked_predicate5 T_checked_predicate6 T_checked_predicate7)

theorem checked : GeometryChecked 2 half d u0 rows :=
  ⟨g_checked, h_checked, det_checked, vol_checked, Γ_checked, R_checked, T_checked⟩

theorem sound : GeometryCorrect 2 half d u0 rows := checked.sound

end Stage0

end QG.Scalar.Scattering.RecoilCertificatePolynomial
