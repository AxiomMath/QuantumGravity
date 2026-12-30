import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReceiverGuideProduct
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideGram

/-! Exact factorial normalization for the full original receiver list. -/

noncomputable section
open Set MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.OldExchange hiding Mode
open QG.Canonical.GuideOffset (Mode)

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

variable (A : Guides U oldModes oldCount) (dates : t.Port → ℝ) (n : FlightReceiverGuideWord t)
variable (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R)

/-- The full retained occupation has exact unit norm in the original fresh
Fock space, including when several distinct tail modes are occupied. -/
theorem flightReceiverGuideRow_norm : ‖(flightReceiverGuideRow A dates n hR hgap).fresh‖ = 1 := by
  let B := flightReceiverGuideRow A dates n hR hgap
  let N : ℝ := n.counts.totalDegree.factorial * receiverGuideMultiplicity n
  let a := flightReceiverGuidePacket A dates n
  have hN : 0 < N := by dsimp [N, receiverGuideMultiplicity]; positivity
  have hg : sectorPair (range A.freshLine) (freshGuideProduct a) (freshGuideProduct a) = N := by
    rw [freshGuideProduct_orthonormal_gram a (fun i => (n.slotEquiv i).1)
      (receiverGuidePacket_memLp A dates n) (receiverGuidePacket_gram A dates n hR hgap)]
    simp only [receiverGuideSlot_card, N, receiverGuideMultiplicity, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_prod]
  have hs : sectorPair (range A.freshLine) B.wave B.wave = 1 := by
    let z : ℂ := (Real.sqrt N : ℂ)⁻¹
    let f := freshGuideProduct a
    change sectorPair _ (z • f) (z • f) = _
    have he : sectorPair (range A.freshLine) (z • f) (z • f) =
        (conj z * z) * sectorPair (range A.freshLine) f f := by
      unfold sectorPair
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun p => by simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
    rw [he, hg]
    have hsq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = N := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN.le]
    dsimp only [z]
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, hsq]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hN.ne')
  have hn := B.fresh_norm_sq
  rw [hs, Complex.one_re] at hn
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hn)


end QG.Scalar.Records
