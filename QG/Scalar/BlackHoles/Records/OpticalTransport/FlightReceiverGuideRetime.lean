import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReceiverGuideProduct

/-! Exact free retiming of the full receiver list. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.OldExchange hiding Mode
open QG.Canonical.GuideOffset (Mode)

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

variable (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R)

include hR hgap in
theorem flightReceiverGuideMode_retime (D : Receiver t L P) (u : t.Port) (m : Mode R) (q s k : ℝ) :
    D.G u m (q + s) k = cis (s * price t u) * (forward 1 s |k| * D.G u m q k) := by
  rw [D.free u m q s k, ← mul_assoc]
  by_cases hk : 0 ≤ k
  · congr 1
    simp only [cis, forward, abs_of_nonneg hk, div_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have hz : D.G u m q k = 0 := by
      by_contra he
      exact hk (((flightReceiverGuideMode D hR hgap u q).1 m).2.2 (subset_tsupport _ he)).le
    simp [hz]

/-- The physical retimed row uses the same old vector and the exact
product of the carrier phases over all occupied receiver slots. -/
theorem flightReceiverGuideRow_retime (A : Guides U oldModes oldCount) (dates : t.Port → ℝ)
    (n : FlightReceiverGuideWord t) (old : A.old.E) (s : ℝ) :
    let row := flightReceiverGuideRow A dates n hR hgap
    let retimed := flightReceiverGuideRow A (fun u => dates u + s) n hR hgap
    let phase := fun i : Fin n.counts.totalDegree => cis (s * price t (n.slotEquiv i).1.1)
    retimed.physical old = A.split.pair old
      ((∏ i, phase i) • A.freshFock.price.bounded (forward 1 s) row.fresh) := by
  let phase := fun i : Fin n.counts.totalDegree => cis (s * price t (n.slotEquiv i).1.1)
  have hp (i : Fin n.counts.totalDegree) (p : QG.Canonical.OldExchange.Mode) :
      flightReceiverGuidePacket A (fun u => dates u + s) n i p =
        phase i * (forward 1 s |p.2| * flightReceiverGuidePacket A dates n i p) := by
    let j := (n.slotEquiv i).1
    by_cases he : p.1 = A.freshLine j.1
    · simpa only [flightReceiverGuidePacket, insertLine, he, ite_true, phase, j] using
        flightReceiverGuideMode_retime hR hgap D₀ j.1 j.2 (dates j.1) s p.2
    · simp only [flightReceiverGuidePacket, insertLine, j] at he ⊢
      simp only [he, ite_false, mul_zero]
  dsimp only [FlightFreshGuideWave.physical]
  congr 1
  apply FlightFreshGuideWave.fresh_retime
  refine ae_of_all _ fun p => ?_
  simp only [flightReceiverGuideRow, Pi.smul_apply, smul_eq_mul, freshGuideProduct_retime s phase hp p]
  ring


end QG.Scalar.Records
