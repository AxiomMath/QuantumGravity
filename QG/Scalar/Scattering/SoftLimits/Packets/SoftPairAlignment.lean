import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedAngleNull
import QG.Scalar.Scattering.PhaseSpace.PairRestMeasure
import QG.Scalar.Scattering.SoftLimits.Packets.SoftAlignment

/-! Nonvanishing soft gaps for the two-body angular fibre and the signed hard legs. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- Both boosted legs have nonzero soft gap for almost every rest angle. -/
theorem softPairAlignment (P : Four) (hP : P ∈ futureCone) {l : Space3} (hl : l ≠ 0) :
    ∀ᵐ n ∂phaseTwo, ∀ i,
      let t := nullVec (boostedRestPair P n i)
      t.1 - ⟪t.2, unitDirection l⟫_ℝ ≠ 0 := by
  let m := invariantMass P / 2
  have hm : 0 < m := half_pos (invariantMass_pos_of_future P hP)
  have hFirst := ae_boosted_softGap_ne_zero hP (LinearIsometryEquiv.refl ℝ Space3) hl hm
  have hSecond := ae_boosted_softGap_ne_zero hP (LinearIsometryEquiv.neg ℝ) hl hm
  filter_upwards [hFirst, hSecond] with n hnFirst hnSecond i
  have hNull : nullVec (boostedRestPair P n i) =
      boostTo P (nullVec (opposite (invariantMass P) n.val i)) :=
    Prod.ext (boostTo_null_energy P hP _).symm rfl
  dsimp only
  rw [hNull]
  fin_cases i
  · exact hnFirst
  · have hOpposite : opposite (invariantMass P) n.val 1 = m • (-n.val) := by
      change (-invariantMass P / 2) • n.val = m • (-n.val)
      rw [neg_div, neg_smul, smul_neg]
    change let t := boostTo P (nullVec (opposite (invariantMass P) n.val 1))
           t.1 - ⟪t.2, unitDirection l⟫_ℝ ≠ 0
    dsimp only
    rw [hOpposite]
    exact hnSecond

/-- For almost every three-leg shell, all four signed hard gaps are
nonzero for almost every angle of the conserving incoming pair. -/
theorem softShellAlignment :
    ∀ᵐ k : Shell 3 ∂volume, total (firstTwo k) ∈ futureCone → k 2 ≠ 0 →
      ∀ᵐ n ∂phaseTwo, ∀ i,
        let t := signedLegs (boostedRestPair (total (firstTwo k)) n) (firstTwo k) i
        t.1 - ⟪t.2, unitDirection (k 2)⟫_ℝ ≠ 0 := by
  filter_upwards [softShift_ae_alignment] with k hOutgoing hP hl
  filter_upwards [softPairAlignment (total (firstTwo k)) hP hl] with n hIncoming i
  rcases i with j | j
  · exact hIncoming j
  · let t := nullVec (firstTwo k j)
    change (-t).1 - ⟪(-t).2, unitDirection (k 2)⟫_ℝ ≠ 0
    rw [Prod.fst_neg, Prod.snd_neg, inner_neg_left, neg_sub_neg, ← neg_sub]
    exact neg_ne_zero.mpr (hOutgoing j)

end QG.Scalar.Scattering
