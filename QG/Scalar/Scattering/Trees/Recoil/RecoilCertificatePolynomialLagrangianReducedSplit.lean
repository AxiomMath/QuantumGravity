import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialGeometryReducedData
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialEuler

noncomputable section

namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel RecoilClearing RecoilArithmetic
open RecoilCertificate (Subset fromMask mask_blocks)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Stage2ReducedSplit

private def terminalTraceRows : Data := #[
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[literal [0, 0, 0, 0, 0, 0, 0, 0, (mkRat (-5) 4), 0, (mkRat (-3) 4), 0, (mkRat (7) 2), 0, -3, 0, (mkRat (-33) 4), 0, (mkRat (49) 4), 0, (mkRat (29) 2), 0, -12, 0, (mkRat (-39) 4), 0, (mkRat (15) 4), 0, (mkRat (-3) 2), 0, -1, 0, (mkRat (13) 4), 0, (mkRat (3) 4), 0, (mkRat (-1) 2)]],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[0],
  #[literal [0, 0, 0, 0, 0, 0, 0, 0, (mkRat (-5) 4), 0, (mkRat (-3) 4), 0, (mkRat (7) 2), 0, -3, 0, (mkRat (-33) 4), 0, (mkRat (49) 4), 0, (mkRat (29) 2), 0, -12, 0, (mkRat (-39) 4), 0, (mkRat (15) 4), 0, (mkRat (-3) 2), 0, -1, 0, (mkRat (13) 4), 0, (mkRat (3) 4), 0, (mkRat (-1) 2)]],
  #[0],
  #[0],
  #[0],
  #[literal [0, 0, 0, 0, 0, 0, (mkRat (3) 16), 0, (mkRat (-51) 16), 0, (mkRat (131) 16), 0, (mkRat (-99) 16), 0, (mkRat (-769) 16), 0, (mkRat (1201) 16), 0, (mkRat (1711) 16), 0, (mkRat (-2799) 16), 0, (mkRat (-1879) 16), 0, (mkRat (2951) 16), 0, (mkRat (1033) 16), 0, (mkRat (-1513) 16), 0, (mkRat (-235) 16), 0, (mkRat (315) 16), 0, (mkRat (5) 16), 0, (mkRat (-5) 16)]],
  #[0],
  #[0],
  #[0],
  #[literal [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (mkRat (9) 4), 0, 2, 0, -10, 0, 6, 0, 47, 0, -30, 0, -134, 0, 22, 0, (mkRat (379) 2), 0, 22, 0, -134, 0, -30, 0, 47, 0, 6, 0, -10, 0, 2, 0, (mkRat (9) 4)]]
]
private def terminalTrace := scalarRows terminalTraceRows

private def terminalTrace_checked_predicate := limitCheck 5 (checkScalar terminalTrace (lagTrace rows half))
private theorem terminalTrace_checked_predicate0 : (List.range' 0 4).all terminalTrace_checked_predicate = true := by
  decide +kernel
private theorem terminalTrace_checked_predicate1 : (List.range' 4 4).all terminalTrace_checked_predicate = true := by
  decide +kernel
private theorem terminalTrace_checked_predicate2 : (List.range' 8 4).all terminalTrace_checked_predicate = true := by
  decide +kernel
private theorem terminalTrace_checked_predicate3 : (List.range' 12 4).all terminalTrace_checked_predicate = true := by
  decide +kernel
private theorem terminalTrace_checked_predicate4 : (List.range' 16 4).all terminalTrace_checked_predicate = true := by
  decide +kernel
private theorem terminalTrace_checked_predicate5 : (List.range' 20 4).all terminalTrace_checked_predicate = true := by
  decide +kernel
private theorem terminalTrace_checked_predicate6 : (List.range' 24 4).all terminalTrace_checked_predicate = true := by
  decide +kernel
private theorem terminalTrace_checked_predicate7 : (List.range' 28 4).all terminalTrace_checked_predicate = true := by
  decide +kernel

private theorem terminalTrace_checked : MaskAgree 5 terminalTrace (lagTrace rows half) :=
  scalar_checked (mask_blocks terminalTrace_checked_predicate0 terminalTrace_checked_predicate1 terminalTrace_checked_predicate2 terminalTrace_checked_predicate3 terminalTrace_checked_predicate4 terminalTrace_checked_predicate5 terminalTrace_checked_predicate6 terminalTrace_checked_predicate7)

def reducedTarget : C :=
  den ^ 4 * r ^ 2 * quarter * (9 * (1 - r ^ 2) ^ 4 + 8 * r ^ 2 * (1 + (r ^ 2) ^ 2))

private theorem reduced_comparison : convolution rows.vol terminalTrace 31 = reducedTarget := by
  decide +kernel

private theorem reduced_value
    (sound : GeometryCorrect 5 half d u rows) :
    jetLagrangianAt 1 2 half (-1) (read d) (read u) Finset.univ = reducedTarget := by
  rw [← lagrangian_checked sound terminalTrace_checked Finset.univ (card_le_five Finset.univ)]
  change convolution rows.vol terminalTrace (RecoilCertificate.maskOf (Finset.univ : Subset)) = _
  rw [show RecoilCertificate.maskOf (Finset.univ : Subset) = 31 by decide +kernel]
  exact reduced_comparison

theorem terminal
    (sound : GeometryCorrect 5 half d u rows)
    (scale : read u2 = scaleJetByCard (den ^ 2) (read u)) :
    jetLagrangianAt 1 2 half (-1) (read d) (read u2) Finset.univ =
      recoilClearedTarget r quarter := by
  rw [scale, jetLagrangianAt_grade]
  change (den ^ 2) ^ 5 • jetLagrangianAt 1 2 half (-1) (read d) (read u) Finset.univ = _
  rw [reduced_value sound, smul_eq_mul]
  unfold reducedTarget den recoilClearedTarget
  ring

end Stage2ReducedSplit

end QG.Scalar.Scattering.RecoilCertificatePolynomial
