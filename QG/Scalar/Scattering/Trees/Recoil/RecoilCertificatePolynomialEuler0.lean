import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometry0
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialEuler

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage0

private def traceRRows : Data := #[
  #[0],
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
  #[literal [0, 0, 0, 0, (mkRat (3) 2), 0, (mkRat (-1) 2), 0, (mkRat (-7) 2), 0, (mkRat (1) 2), 0, (mkRat (5) 2), 0, (mkRat (1) 2), 0, (mkRat (-1) 2), 0, (mkRat (-1) 2)]],
  #[],
  #[],
  #[],
  #[0],
  #[0],
  #[0],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (3) 2), 0, (mkRat (-1) 2), 0, (mkRat (-7) 2), 0, (mkRat (1) 2), 0, (mkRat (5) 2), 0, (mkRat (1) 2), 0, (mkRat (-1) 2), 0, (mkRat (-1) 2)]],
  #[],
  #[],
  #[],
  #[literal [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 31, 0, -68, 0, 31, 0, 2, 0, 1]],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def traceR := scalarRows traceRRows

private def traceTRows : Data := #[
  #[0],
  #[0],
  #[0],
  #[literal [0, 0, 0, 0, 2, 0, 4, 0, -2, 0, -8, 0, -2, 0, 4, 0, 2]],
  #[0],
  #[0],
  #[0],
  #[],
  #[0],
  #[0],
  #[0],
  #[],
  #[0],
  #[],
  #[],
  #[],
  #[0],
  #[0],
  #[0],
  #[],
  #[0],
  #[],
  #[],
  #[],
  #[0],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def traceT := scalarRows traceTRows

private def adjRows : Data := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, literal [0, 0, 0, 0, -1, 0, -2, 0, 1, 0, 4, 0, 1, 0, -2, 0, -1], 0, 0, 0, 0, literal [0, 0, 0, 0, -1, 0, -2, 0, 1, 0, 4, 0, 1, 0, -2, 0, -1], 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (1) 2), 0, -2, 0, 5, 0, 2, 0, -10, 0, 2, 0, 3, 0, -2, 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, (mkRat (-13) 2), 0, (mkRat (5) 2), 0, (mkRat (23) 2), 0, (mkRat (-13) 2), 0, (mkRat (-7) 2), 0, (mkRat (7) 2), 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, (mkRat (-3) 2), 0, 4, 0, 0, 0, -6, 0, 3, 0, 0, 0, 0, 0, 2, 0, (mkRat (-3) 2)], 0, literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, (mkRat (-13) 2), 0, (mkRat (5) 2), 0, (mkRat (23) 2), 0, (mkRat (-13) 2), 0, (mkRat (-7) 2), 0, (mkRat (7) 2), 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, 1, 0, 6, 0, -7, 0, -10, 0, 11, 0, 2, 0, -5, 0, 2], literal [0, 0, 0, 0, 0, (mkRat (-7) 2), 0, (mkRat (9) 2), 0, (mkRat (9) 2), 0, (mkRat (-15) 2), 0, (mkRat (3) 2), 0, (mkRat (3) 2), 0, (mkRat (-5) 2), 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, (mkRat (-3) 2), 0, 4, 0, 0, 0, -6, 0, 3, 0, 0, 0, 0, 0, 2, 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, 0, (mkRat (-7) 2), 0, (mkRat (9) 2), 0, (mkRat (9) 2), 0, (mkRat (-15) 2), 0, (mkRat (3) 2), 0, (mkRat (3) 2), 0, (mkRat (-5) 2), 0, (mkRat (3) 2)], literal [0, 0, 0, 0, (mkRat (9) 2), 0, -2, 0, -7, 0, 2, 0, 2, 0, 2, 0, -1, 0, -2, 0, (mkRat (3) 2)], 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, -8, 0, 5, 0, 12, 0, -13, 0, 0, 0, 7, 0, -4]],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (1) 2), 0, -2, 0, 5, 0, 2, 0, -10, 0, 2, 0, 3, 0, -2, 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (13) 2), 0, (mkRat (-5) 2), 0, (mkRat (-23) 2), 0, (mkRat (13) 2), 0, (mkRat (7) 2), 0, (mkRat (-7) 2), 0, (mkRat (3) 2)], literal [0, 0, 0, 0, (mkRat (-3) 2), 0, 4, 0, 0, 0, -6, 0, 3, 0, 0, 0, 0, 0, 2, 0, (mkRat (-3) 2)], 0, literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (13) 2), 0, (mkRat (-5) 2), 0, (mkRat (-23) 2), 0, (mkRat (13) 2), 0, (mkRat (7) 2), 0, (mkRat (-7) 2), 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 1, 0, 6, 0, -7, 0, -10, 0, 11, 0, 2, 0, -5, 0, 2], literal [0, 0, 0, 0, 0, (mkRat (7) 2), 0, (mkRat (-9) 2), 0, (mkRat (-9) 2), 0, (mkRat (15) 2), 0, (mkRat (-3) 2), 0, (mkRat (-3) 2), 0, (mkRat (5) 2), 0, (mkRat (-3) 2)], 0, literal [0, 0, 0, 0, (mkRat (-3) 2), 0, 4, 0, 0, 0, -6, 0, 3, 0, 0, 0, 0, 0, 2, 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, 0, (mkRat (7) 2), 0, (mkRat (-9) 2), 0, (mkRat (-9) 2), 0, (mkRat (15) 2), 0, (mkRat (-3) 2), 0, (mkRat (-3) 2), 0, (mkRat (5) 2), 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, (mkRat (9) 2), 0, -2, 0, -7, 0, 2, 0, 2, 0, 2, 0, -1, 0, -2, 0, (mkRat (3) 2)], 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, -8, 0, 5, 0, 12, 0, -13, 0, 0, 0, 7, 0, -4]],
  #[],
  #[],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (3) 2), 0, -8, 0, 26, 0, -56, 0, 73, 0, -56, 0, 26, 0, -8, 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, (mkRat (3) 2), 0, -5, 0, 13, 0, -17, 0, 0, 0, 17, 0, -13, 0, 5, 0, (mkRat (-3) 2)], 0, 0, literal [0, 0, 0, 0, 0, 0, 8, 0, 16, 0, -8, 0, -32, 0, -8, 0, 16, 0, 8], 0, 0, literal [0, 0, 0, 0, (mkRat (3) 2), 0, -5, 0, 13, 0, -17, 0, 0, 0, 17, 0, -13, 0, 5, 0, (mkRat (-3) 2)], 0, literal [0, 0, 0, 0, (mkRat (3) 2), 0, -2, 0, 6, 0, 2, 0, -15, 0, 2, 0, 6, 0, -2, 0, (mkRat (3) 2)], 0, 0, 0, 0, literal [0, 0, 0, 0, 0, 0, -10, 0, 12, 0, 74, 0, -152, 0, 74, 0, 12, 0, -10]],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def adj := matrixRows adjRows

private def hAdjRows : Data := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, literal [0, 0, 0, 0, -1, 0, -2, 0, 1, 0, 4, 0, 1, 0, -2, 0, -1], 0, 0, 0, 0, literal [0, 0, 0, 0, -1, 0, -2, 0, 1, 0, 4, 0, 1, 0, -2, 0, -1], 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (-1) 2), 0, 2, 0, -5, 0, -2, 0, 10, 0, -2, 0, -3, 0, 2, 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (13) 2), 0, (mkRat (-5) 2), 0, (mkRat (-23) 2), 0, (mkRat (13) 2), 0, (mkRat (7) 2), 0, (mkRat (-7) 2), 0, (mkRat (3) 2)], literal [0, 0, 0, 0, (mkRat (3) 2), 0, -4, 0, 0, 0, 6, 0, -3, 0, 0, 0, 0, 0, -2, 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, (mkRat (-13) 2), 0, (mkRat (5) 2), 0, (mkRat (23) 2), 0, (mkRat (-13) 2), 0, (mkRat (-7) 2), 0, (mkRat (7) 2), 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, 1, 0, 6, 0, -7, 0, -10, 0, 11, 0, 2, 0, -5, 0, 2], literal [0, 0, 0, 0, 0, (mkRat (-7) 2), 0, (mkRat (9) 2), 0, (mkRat (9) 2), 0, (mkRat (-15) 2), 0, (mkRat (3) 2), 0, (mkRat (3) 2), 0, (mkRat (-5) 2), 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, (mkRat (-3) 2), 0, 4, 0, 0, 0, -6, 0, 3, 0, 0, 0, 0, 0, 2, 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, 0, (mkRat (-7) 2), 0, (mkRat (9) 2), 0, (mkRat (9) 2), 0, (mkRat (-15) 2), 0, (mkRat (3) 2), 0, (mkRat (3) 2), 0, (mkRat (-5) 2), 0, (mkRat (3) 2)], literal [0, 0, 0, 0, (mkRat (9) 2), 0, -2, 0, -7, 0, 2, 0, 2, 0, 2, 0, -1, 0, -2, 0, (mkRat (3) 2)], 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, -8, 0, 5, 0, 12, 0, -13, 0, 0, 0, 7, 0, -4]],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (-1) 2), 0, 2, 0, -5, 0, -2, 0, 10, 0, -2, 0, -3, 0, 2, 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, (mkRat (-13) 2), 0, (mkRat (5) 2), 0, (mkRat (23) 2), 0, (mkRat (-13) 2), 0, (mkRat (-7) 2), 0, (mkRat (7) 2), 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, (mkRat (3) 2), 0, -4, 0, 0, 0, 6, 0, -3, 0, 0, 0, 0, 0, -2, 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (13) 2), 0, (mkRat (-5) 2), 0, (mkRat (-23) 2), 0, (mkRat (13) 2), 0, (mkRat (7) 2), 0, (mkRat (-7) 2), 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 1, 0, 6, 0, -7, 0, -10, 0, 11, 0, 2, 0, -5, 0, 2], literal [0, 0, 0, 0, 0, (mkRat (7) 2), 0, (mkRat (-9) 2), 0, (mkRat (-9) 2), 0, (mkRat (15) 2), 0, (mkRat (-3) 2), 0, (mkRat (-3) 2), 0, (mkRat (5) 2), 0, (mkRat (-3) 2)], 0, literal [0, 0, 0, 0, (mkRat (-3) 2), 0, 4, 0, 0, 0, -6, 0, 3, 0, 0, 0, 0, 0, 2, 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, 0, (mkRat (7) 2), 0, (mkRat (-9) 2), 0, (mkRat (-9) 2), 0, (mkRat (15) 2), 0, (mkRat (-3) 2), 0, (mkRat (-3) 2), 0, (mkRat (5) 2), 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, (mkRat (9) 2), 0, -2, 0, -7, 0, 2, 0, 2, 0, 2, 0, -1, 0, -2, 0, (mkRat (3) 2)], 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, -8, 0, 5, 0, 12, 0, -13, 0, 0, 0, 7, 0, -4]],
  #[],
  #[],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (-3) 2), 0, 8, 0, -26, 0, 56, 0, -73, 0, 56, 0, -26, 0, 8, 0, (mkRat (-3) 2)], 0, literal [0, 0, 0, 0, (mkRat (-3) 2), 0, 5, 0, -13, 0, 17, 0, 0, 0, -17, 0, 13, 0, -5, 0, (mkRat (3) 2)], 0, 0, literal [0, 0, 0, 0, 0, 0, 8, 0, 16, 0, -8, 0, -32, 0, -8, 0, 16, 0, 8], 0, 0, literal [0, 0, 0, 0, (mkRat (3) 2), 0, -5, 0, 13, 0, -17, 0, 0, 0, 17, 0, -13, 0, 5, 0, (mkRat (-3) 2)], 0, literal [0, 0, 0, 0, (mkRat (3) 2), 0, -2, 0, 6, 0, 2, 0, -15, 0, 2, 0, 6, 0, -2, 0, (mkRat (3) 2)], 0, 0, 0, 0, literal [0, 0, 0, 0, 0, 0, -10, 0, 12, 0, 74, 0, -152, 0, 74, 0, 12, 0, -10]],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def hAdj := matrixRows hAdjRows

private def raisedRows : Data := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, literal [0, 0, 0, 0, -1, 0, -2, 0, 1, 0, 4, 0, 1, 0, -2, 0, -1], 0, 0, 0, 0, literal [0, 0, 0, 0, -1, 0, -2, 0, 1, 0, 4, 0, 1, 0, -2, 0, -1], 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (1) 2), 0, -2, 0, 5, 0, 2, 0, -10, 0, 2, 0, 3, 0, -2, 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (13) 2), 0, (mkRat (-5) 2), 0, (mkRat (-23) 2), 0, (mkRat (13) 2), 0, (mkRat (7) 2), 0, (mkRat (-7) 2), 0, (mkRat (3) 2)], literal [0, 0, 0, 0, (mkRat (3) 2), 0, -4, 0, 0, 0, 6, 0, -3, 0, 0, 0, 0, 0, -2, 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (13) 2), 0, (mkRat (-5) 2), 0, (mkRat (-23) 2), 0, (mkRat (13) 2), 0, (mkRat (7) 2), 0, (mkRat (-7) 2), 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 1, 0, 6, 0, -7, 0, -10, 0, 11, 0, 2, 0, -5, 0, 2], literal [0, 0, 0, 0, 0, (mkRat (-7) 2), 0, (mkRat (9) 2), 0, (mkRat (9) 2), 0, (mkRat (-15) 2), 0, (mkRat (3) 2), 0, (mkRat (3) 2), 0, (mkRat (-5) 2), 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, (mkRat (3) 2), 0, -4, 0, 0, 0, 6, 0, -3, 0, 0, 0, 0, 0, -2, 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 0, (mkRat (-7) 2), 0, (mkRat (9) 2), 0, (mkRat (9) 2), 0, (mkRat (-15) 2), 0, (mkRat (3) 2), 0, (mkRat (3) 2), 0, (mkRat (-5) 2), 0, (mkRat (3) 2)], literal [0, 0, 0, 0, (mkRat (9) 2), 0, -2, 0, -7, 0, 2, 0, 2, 0, 2, 0, -1, 0, -2, 0, (mkRat (3) 2)], 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, -8, 0, 5, 0, 12, 0, -13, 0, 0, 0, 7, 0, -4]],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (1) 2), 0, -2, 0, 5, 0, 2, 0, -10, 0, 2, 0, 3, 0, -2, 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, (mkRat (-13) 2), 0, (mkRat (5) 2), 0, (mkRat (23) 2), 0, (mkRat (-13) 2), 0, (mkRat (-7) 2), 0, (mkRat (7) 2), 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, (mkRat (3) 2), 0, -4, 0, 0, 0, 6, 0, -3, 0, 0, 0, 0, 0, -2, 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, (mkRat (-13) 2), 0, (mkRat (5) 2), 0, (mkRat (23) 2), 0, (mkRat (-13) 2), 0, (mkRat (-7) 2), 0, (mkRat (7) 2), 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, 1, 0, 6, 0, -7, 0, -10, 0, 11, 0, 2, 0, -5, 0, 2], literal [0, 0, 0, 0, 0, (mkRat (7) 2), 0, (mkRat (-9) 2), 0, (mkRat (-9) 2), 0, (mkRat (15) 2), 0, (mkRat (-3) 2), 0, (mkRat (-3) 2), 0, (mkRat (5) 2), 0, (mkRat (-3) 2)], 0, literal [0, 0, 0, 0, (mkRat (3) 2), 0, -4, 0, 0, 0, 6, 0, -3, 0, 0, 0, 0, 0, -2, 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 0, (mkRat (7) 2), 0, (mkRat (-9) 2), 0, (mkRat (-9) 2), 0, (mkRat (15) 2), 0, (mkRat (-3) 2), 0, (mkRat (-3) 2), 0, (mkRat (5) 2), 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, (mkRat (9) 2), 0, -2, 0, -7, 0, 2, 0, 2, 0, 2, 0, -1, 0, -2, 0, (mkRat (3) 2)], 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, -8, 0, 5, 0, 12, 0, -13, 0, 0, 0, 7, 0, -4]],
  #[],
  #[],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (3) 2), 0, -8, 0, 26, 0, -56, 0, 73, 0, -56, 0, 26, 0, -8, 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, (mkRat (-3) 2), 0, 5, 0, -13, 0, 17, 0, 0, 0, -17, 0, 13, 0, -5, 0, (mkRat (3) 2)], 0, 0, literal [0, 0, 0, 0, 0, 0, 8, 0, 16, 0, -8, 0, -32, 0, -8, 0, 16, 0, 8], 0, 0, literal [0, 0, 0, 0, (mkRat (-3) 2), 0, 5, 0, -13, 0, 17, 0, 0, 0, -17, 0, 13, 0, -5, 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, (mkRat (3) 2), 0, -2, 0, 6, 0, 2, 0, -15, 0, 2, 0, 6, 0, -2, 0, (mkRat (3) 2)], 0, 0, 0, 0, literal [0, 0, 0, 0, 0, 0, -10, 0, 12, 0, 74, 0, -152, 0, 74, 0, 12, 0, -10]],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def raised := matrixRows raisedRows

private def waveRowsRows : Data := #[
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[literal [0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -4, 0, -1, 0, 2, 0, 1]],
  #[literal [0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -4, 0, -1, 0, 2, 0, 1]],
  #[],
  #[0],
  #[literal [0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -4, 0, -1, 0, 2, 0, 1]],
  #[literal [0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -4, 0, -1, 0, 2, 0, 1]],
  #[],
  #[0],
  #[],
  #[],
  #[],
  #[0],
  #[literal [0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -4, 0, -1, 0, 2, 0, 1]],
  #[literal [0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -4, 0, -1, 0, 2, 0, 1]],
  #[],
  #[0],
  #[],
  #[],
  #[],
  #[0],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def waveRows := scalarRows waveRowsRows

private def ERows : Data := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, literal [0, 0, 0, 0, -1, 0, -2, 0, 1, 0, 4, 0, 1, 0, -2, 0, -1], 0, 0, 0, 0, literal [0, 0, 0, 0, -1, 0, -2, 0, 1, 0, 4, 0, 1, 0, -2, 0, -1], 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -4, 0, -1, 0, 2, 0, 1]],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -4, 0, -1, 0, 2, 0, 1]],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -4, 0, -1, 0, 2, 0, 1]],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -4, 0, -1, 0, 2, 0, 1]],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (1) 2), 0, -2, 0, 5, 0, 2, 0, -10, 0, 2, 0, 3, 0, -2, 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (13) 2), 0, (mkRat (-5) 2), 0, (mkRat (-23) 2), 0, (mkRat (13) 2), 0, (mkRat (7) 2), 0, (mkRat (-7) 2), 0, (mkRat (3) 2)], literal [0, 0, 0, 0, (mkRat (3) 2), 0, -4, 0, 0, 0, 6, 0, -3, 0, 0, 0, 0, 0, -2, 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, 0, (mkRat (-1) 2), 0, (mkRat (13) 2), 0, (mkRat (-5) 2), 0, (mkRat (-23) 2), 0, (mkRat (13) 2), 0, (mkRat (7) 2), 0, (mkRat (-7) 2), 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 1, 0, 6, 0, -7, 0, -10, 0, 11, 0, 2, 0, -5, 0, 2], literal [0, 0, 0, 0, 0, (mkRat (-7) 2), 0, (mkRat (9) 2), 0, (mkRat (9) 2), 0, (mkRat (-15) 2), 0, (mkRat (3) 2), 0, (mkRat (3) 2), 0, (mkRat (-5) 2), 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, (mkRat (3) 2), 0, -4, 0, 0, 0, 6, 0, -3, 0, 0, 0, 0, 0, -2, 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 0, (mkRat (-7) 2), 0, (mkRat (9) 2), 0, (mkRat (9) 2), 0, (mkRat (-15) 2), 0, (mkRat (3) 2), 0, (mkRat (3) 2), 0, (mkRat (-5) 2), 0, (mkRat (3) 2)], literal [0, 0, 0, 0, (mkRat (9) 2), 0, -2, 0, -7, 0, 2, 0, 2, 0, 2, 0, -1, 0, -2, 0, (mkRat (3) 2)], 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, -8, 0, 5, 0, 12, 0, -13, 0, 0, 0, 7, 0, -4], 0],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -4, 0, -1, 0, 2, 0, 1]],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, 2, 0, -1, 0, -4, 0, -1, 0, 2, 0, 1]],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (1) 2), 0, -2, 0, 5, 0, 2, 0, -10, 0, 2, 0, 3, 0, -2, 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, (mkRat (-13) 2), 0, (mkRat (5) 2), 0, (mkRat (23) 2), 0, (mkRat (-13) 2), 0, (mkRat (-7) 2), 0, (mkRat (7) 2), 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, (mkRat (3) 2), 0, -4, 0, 0, 0, 6, 0, -3, 0, 0, 0, 0, 0, -2, 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, 0, (mkRat (1) 2), 0, (mkRat (-13) 2), 0, (mkRat (5) 2), 0, (mkRat (23) 2), 0, (mkRat (-13) 2), 0, (mkRat (-7) 2), 0, (mkRat (7) 2), 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, 1, 0, 6, 0, -7, 0, -10, 0, 11, 0, 2, 0, -5, 0, 2], literal [0, 0, 0, 0, 0, (mkRat (7) 2), 0, (mkRat (-9) 2), 0, (mkRat (-9) 2), 0, (mkRat (15) 2), 0, (mkRat (-3) 2), 0, (mkRat (-3) 2), 0, (mkRat (5) 2), 0, (mkRat (-3) 2)], 0, literal [0, 0, 0, 0, (mkRat (3) 2), 0, -4, 0, 0, 0, 6, 0, -3, 0, 0, 0, 0, 0, -2, 0, (mkRat (3) 2)], literal [0, 0, 0, 0, 0, (mkRat (7) 2), 0, (mkRat (-9) 2), 0, (mkRat (-9) 2), 0, (mkRat (15) 2), 0, (mkRat (-3) 2), 0, (mkRat (-3) 2), 0, (mkRat (5) 2), 0, (mkRat (-3) 2)], literal [0, 0, 0, 0, (mkRat (9) 2), 0, -2, 0, -7, 0, 2, 0, 2, 0, 2, 0, -1, 0, -2, 0, (mkRat (3) 2)], 0, 0, 0, 0, literal [0, 0, 0, 0, 1, 0, -8, 0, 5, 0, 12, 0, -13, 0, 0, 0, 7, 0, -4], 0],
  #[],
  #[],
  #[],
  #[literal [0, 0, 0, 0, (mkRat (3) 2), 0, -8, 0, 26, 0, -56, 0, 73, 0, -56, 0, 26, 0, -8, 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, (mkRat (-3) 2), 0, 5, 0, -13, 0, 17, 0, 0, 0, -17, 0, 13, 0, -5, 0, (mkRat (3) 2)], 0, 0, literal [0, 0, 0, 0, 0, 0, 8, 0, 16, 0, -8, 0, -32, 0, -8, 0, 16, 0, 8], 0, 0, literal [0, 0, 0, 0, (mkRat (-3) 2), 0, 5, 0, -13, 0, 17, 0, 0, 0, -17, 0, 13, 0, -5, 0, (mkRat (3) 2)], 0, literal [0, 0, 0, 0, (mkRat (3) 2), 0, -2, 0, 6, 0, 2, 0, -15, 0, 2, 0, 6, 0, -2, 0, (mkRat (3) 2)], 0, 0, 0, 0, literal [0, 0, 0, 0, 0, 0, -10, 0, 12, 0, 74, 0, -152, 0, 74, 0, 12, 0, -10], 0],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def E := modeRows ERows

def eulerRows : EulerRows C := ⟨traceR, traceT, adj, hAdj, raised, waveRows, E⟩

private def traceR_checked_predicate := limitCheck 2 (checkScalar traceR ((fun m => half * trace rows.h rows.R m)))
private theorem traceR_checked_predicate0 : (List.range' 0 4).all traceR_checked_predicate = true := by
  decide +kernel
private theorem traceR_checked_predicate1 : (List.range' 4 4).all traceR_checked_predicate = true := by
  decide +kernel
private theorem traceR_checked_predicate2 : (List.range' 8 4).all traceR_checked_predicate = true := by
  decide +kernel
private theorem traceR_checked_predicate3 : (List.range' 12 4).all traceR_checked_predicate = true := by
  decide +kernel
private theorem traceR_checked_predicate4 : (List.range' 16 4).all traceR_checked_predicate = true := by
  decide +kernel
private theorem traceR_checked_predicate5 : (List.range' 20 4).all traceR_checked_predicate = true := by
  decide +kernel
private theorem traceR_checked_predicate6 : (List.range' 24 4).all traceR_checked_predicate = true := by
  decide +kernel
private theorem traceR_checked_predicate7 : (List.range' 28 4).all traceR_checked_predicate = true := by
  decide +kernel

private theorem traceR_checked : MaskAgree 2 traceR ((fun m => half * trace rows.h rows.R m)) :=
  scalar_checked (mask_blocks traceR_checked_predicate0 traceR_checked_predicate1 traceR_checked_predicate2 traceR_checked_predicate3 traceR_checked_predicate4 traceR_checked_predicate5 traceR_checked_predicate6 traceR_checked_predicate7)

private def traceT_checked_predicate := limitCheck 2 (checkScalar traceT ((fun m => half * trace rows.h rows.T m)))
private theorem traceT_checked_predicate0 : (List.range' 0 4).all traceT_checked_predicate = true := by
  decide +kernel
private theorem traceT_checked_predicate1 : (List.range' 4 4).all traceT_checked_predicate = true := by
  decide +kernel
private theorem traceT_checked_predicate2 : (List.range' 8 4).all traceT_checked_predicate = true := by
  decide +kernel
private theorem traceT_checked_predicate3 : (List.range' 12 4).all traceT_checked_predicate = true := by
  decide +kernel
private theorem traceT_checked_predicate4 : (List.range' 16 4).all traceT_checked_predicate = true := by
  decide +kernel
private theorem traceT_checked_predicate5 : (List.range' 20 4).all traceT_checked_predicate = true := by
  decide +kernel
private theorem traceT_checked_predicate6 : (List.range' 24 4).all traceT_checked_predicate = true := by
  decide +kernel
private theorem traceT_checked_predicate7 : (List.range' 28 4).all traceT_checked_predicate = true := by
  decide +kernel

private theorem traceT_checked : MaskAgree 2 traceT ((fun m => half * trace rows.h rows.T m)) :=
  scalar_checked (mask_blocks traceT_checked_predicate0 traceT_checked_predicate1 traceT_checked_predicate2 traceT_checked_predicate3 traceT_checked_predicate4 traceT_checked_predicate5 traceT_checked_predicate6 traceT_checked_predicate7)

private def adj_checked_predicate := limitCheck 2 (checkMatrix adj (adjust half rows traceR traceT))
private theorem adj_checked_predicate0 : (List.range' 0 4).all adj_checked_predicate = true := by
  decide +kernel
private theorem adj_checked_predicate1 : (List.range' 4 4).all adj_checked_predicate = true := by
  decide +kernel
private theorem adj_checked_predicate2 : (List.range' 8 4).all adj_checked_predicate = true := by
  decide +kernel
private theorem adj_checked_predicate3 : (List.range' 12 4).all adj_checked_predicate = true := by
  decide +kernel
private theorem adj_checked_predicate4 : (List.range' 16 4).all adj_checked_predicate = true := by
  decide +kernel
private theorem adj_checked_predicate5 : (List.range' 20 4).all adj_checked_predicate = true := by
  decide +kernel
private theorem adj_checked_predicate6 : (List.range' 24 4).all adj_checked_predicate = true := by
  decide +kernel
private theorem adj_checked_predicate7 : (List.range' 28 4).all adj_checked_predicate = true := by
  decide +kernel

private theorem adj_checked : MaskAgree 2 adj (adjust half rows traceR traceT) :=
  matrix_checked (mask_blocks adj_checked_predicate0 adj_checked_predicate1 adj_checked_predicate2 adj_checked_predicate3 adj_checked_predicate4 adj_checked_predicate5 adj_checked_predicate6 adj_checked_predicate7)

private def hAdj_checked_predicate := limitCheck 2 (checkMatrix hAdj (matrixMul rows.h adj))
private theorem hAdj_checked_predicate0 : (List.range' 0 4).all hAdj_checked_predicate = true := by
  decide +kernel
private theorem hAdj_checked_predicate1 : (List.range' 4 4).all hAdj_checked_predicate = true := by
  decide +kernel
private theorem hAdj_checked_predicate2 : (List.range' 8 4).all hAdj_checked_predicate = true := by
  decide +kernel
private theorem hAdj_checked_predicate3 : (List.range' 12 4).all hAdj_checked_predicate = true := by
  decide +kernel
private theorem hAdj_checked_predicate4 : (List.range' 16 4).all hAdj_checked_predicate = true := by
  decide +kernel
private theorem hAdj_checked_predicate5 : (List.range' 20 4).all hAdj_checked_predicate = true := by
  decide +kernel
private theorem hAdj_checked_predicate6 : (List.range' 24 4).all hAdj_checked_predicate = true := by
  decide +kernel
private theorem hAdj_checked_predicate7 : (List.range' 28 4).all hAdj_checked_predicate = true := by
  decide +kernel

private theorem hAdj_checked : MaskAgree 2 hAdj (matrixMul rows.h adj) :=
  matrix_checked (mask_blocks hAdj_checked_predicate0 hAdj_checked_predicate1 hAdj_checked_predicate2 hAdj_checked_predicate3 hAdj_checked_predicate4 hAdj_checked_predicate5 hAdj_checked_predicate6 hAdj_checked_predicate7)

private def raised_checked_predicate := limitCheck 2 (checkMatrix raised (matrixMul hAdj rows.h))
private theorem raised_checked_predicate0 : (List.range' 0 4).all raised_checked_predicate = true := by
  decide +kernel
private theorem raised_checked_predicate1 : (List.range' 4 4).all raised_checked_predicate = true := by
  decide +kernel
private theorem raised_checked_predicate2 : (List.range' 8 4).all raised_checked_predicate = true := by
  decide +kernel
private theorem raised_checked_predicate3 : (List.range' 12 4).all raised_checked_predicate = true := by
  decide +kernel
private theorem raised_checked_predicate4 : (List.range' 16 4).all raised_checked_predicate = true := by
  decide +kernel
private theorem raised_checked_predicate5 : (List.range' 20 4).all raised_checked_predicate = true := by
  decide +kernel
private theorem raised_checked_predicate6 : (List.range' 24 4).all raised_checked_predicate = true := by
  decide +kernel
private theorem raised_checked_predicate7 : (List.range' 28 4).all raised_checked_predicate = true := by
  decide +kernel

private theorem raised_checked : MaskAgree 2 raised (matrixMul hAdj rows.h) :=
  matrix_checked (mask_blocks raised_checked_predicate0 raised_checked_predicate1 raised_checked_predicate2 raised_checked_predicate3 raised_checked_predicate4 raised_checked_predicate5 raised_checked_predicate6 raised_checked_predicate7)

private def wave_checked_predicate := limitCheck 2 (checkScalar waveRows ((wave d rows.h rows.Γ (fun m => (u0 m).2))))
private theorem wave_checked_predicate0 : (List.range' 0 4).all wave_checked_predicate = true := by
  decide +kernel
private theorem wave_checked_predicate1 : (List.range' 4 4).all wave_checked_predicate = true := by
  decide +kernel
private theorem wave_checked_predicate2 : (List.range' 8 4).all wave_checked_predicate = true := by
  decide +kernel
private theorem wave_checked_predicate3 : (List.range' 12 4).all wave_checked_predicate = true := by
  decide +kernel
private theorem wave_checked_predicate4 : (List.range' 16 4).all wave_checked_predicate = true := by
  decide +kernel
private theorem wave_checked_predicate5 : (List.range' 20 4).all wave_checked_predicate = true := by
  decide +kernel
private theorem wave_checked_predicate6 : (List.range' 24 4).all wave_checked_predicate = true := by
  decide +kernel
private theorem wave_checked_predicate7 : (List.range' 28 4).all wave_checked_predicate = true := by
  decide +kernel

private theorem wave_checked : MaskAgree 2 waveRows ((wave d rows.h rows.Γ (fun m => (u0 m).2))) :=
  scalar_checked (mask_blocks wave_checked_predicate0 wave_checked_predicate1 wave_checked_predicate2 wave_checked_predicate3 wave_checked_predicate4 wave_checked_predicate5 wave_checked_predicate6 wave_checked_predicate7)

private def E_checked_predicate := limitCheck 2 (checkMode E (assemble rows eulerRows))
private theorem E_checked_predicate0 : (List.range' 0 4).all E_checked_predicate = true := by
  decide +kernel
private theorem E_checked_predicate1 : (List.range' 4 4).all E_checked_predicate = true := by
  decide +kernel
private theorem E_checked_predicate2 : (List.range' 8 4).all E_checked_predicate = true := by
  decide +kernel
private theorem E_checked_predicate3 : (List.range' 12 4).all E_checked_predicate = true := by
  decide +kernel
private theorem E_checked_predicate4 : (List.range' 16 4).all E_checked_predicate = true := by
  decide +kernel
private theorem E_checked_predicate5 : (List.range' 20 4).all E_checked_predicate = true := by
  decide +kernel
private theorem E_checked_predicate6 : (List.range' 24 4).all E_checked_predicate = true := by
  decide +kernel
private theorem E_checked_predicate7 : (List.range' 28 4).all E_checked_predicate = true := by
  decide +kernel

private theorem E_checked : MaskAgree 2 E (assemble rows eulerRows) :=
  mode_checked (mask_blocks E_checked_predicate0 E_checked_predicate1 E_checked_predicate2 E_checked_predicate3 E_checked_predicate4 E_checked_predicate5 E_checked_predicate6 E_checked_predicate7)

theorem eulerChecked : EulerChecked 2 half d u0 rows eulerRows :=
  ⟨traceR_checked, traceT_checked, adj_checked, hAdj_checked, raised_checked, wave_checked, E_checked⟩

theorem eulerSound : Agree 2 (read E) (jetEulerAt 1 2 half (-1) (read d) (read u0)) :=
  eulerChecked.sound sound

private def advance_checked_predicate := limitCheck 5 (checkMode u1 ((correct den half w u0 E 0)))
private theorem advance_checked_predicate0 : (List.range' 0 4).all advance_checked_predicate = true := by
  decide +kernel
private theorem advance_checked_predicate1 : (List.range' 4 4).all advance_checked_predicate = true := by
  decide +kernel
private theorem advance_checked_predicate2 : (List.range' 8 4).all advance_checked_predicate = true := by
  decide +kernel
private theorem advance_checked_predicate3 : (List.range' 12 4).all advance_checked_predicate = true := by
  decide +kernel
private theorem advance_checked_predicate4 : (List.range' 16 4).all advance_checked_predicate = true := by
  decide +kernel
private theorem advance_checked_predicate5 : (List.range' 20 4).all advance_checked_predicate = true := by
  decide +kernel
private theorem advance_checked_predicate6 : (List.range' 24 4).all advance_checked_predicate = true := by
  decide +kernel
private theorem advance_checked_predicate7 : (List.range' 28 4).all advance_checked_predicate = true := by
  decide +kernel

private theorem advance_checked : MaskAgree 5 u1 ((correct den half w u0 E 0)) :=
  mode_checked (mask_blocks advance_checked_predicate0 advance_checked_predicate1 advance_checked_predicate2 advance_checked_predicate3 advance_checked_predicate4 advance_checked_predicate5 advance_checked_predicate6 advance_checked_predicate7)

theorem advance :
    read u1 = fun A => den ^ A.card • read u0 A + if A.card = 2 then
      jetDeDonder half (den ^ (A.card - 1) * read w A)
        (jetEulerAt 1 2 half (-1) (read d) (read u0) A) else 0 :=
  correct_checked card_le_five eulerSound advance_checked

end Stage0

end QG.Scalar.Scattering.RecoilCertificatePolynomial
