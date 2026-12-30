import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReachedReceiverExpansion
import QG.Scalar.BlackHoles.Records.OpticalTransport.MountedFlightBarePlacement

/-! Exact free guide and spectator transport on the original reached rows. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank
open QG.Canonical.OldExchange
open private kit_free_factor from QG.Scalar.BlackHoles.Records.Histories.LoadedEntranceGraph

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {ι : Type}
variable {E : Base x d R} {T : Ports E t} {P₀ : Tape}
variable {D₀ : Receiver t L P₀} {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀}
variable {counter : Spectrum U.other} {digit : ℕ → U.other.E}
variable {J : Registers Z U counter digit}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}
variable {hR : 0 < R}

/-- The original carrier for each occupied native slot, with every port
and every mode counted with its occupation multiplicity. -/
def FlightReceiverGuideWord.carrierPrice (n : FlightReceiverGuideWord t) : ℝ :=
  ∑ i : Fin n.counts.totalDegree, price t (n.slotEquiv i).1.1

private theorem receiverCarrier_mul_forward (n : FlightReceiverGuideWord t) (s : ℝ) :
    (∏ i : Fin n.counts.totalDegree, cis (s * price t (n.slotEquiv i).1.1)) *
      forward 1 s n.carrierPrice = 1 := by
  simp only [cis, forward, div_one, ← Complex.exp_sum, ← Finset.mul_sum,
    ← Complex.ofReal_sum, FlightReceiverGuideWord.carrierPrice, ← Complex.exp_add]
  rw [show _ + _ = (0 : ℂ) by ring, Complex.exp_zero]

/-- Absolute guide evolution retimes the same full occupation word.
All nonconstant detuning stays in the retimed native row. -/
theorem flightReceiverGuideRow_free (G₀ : Guides U oldModes oldCount)
    (hgap : 1 < guideWidth d R * gap d R) (dates : t.Port → ℝ)
    (n : FlightReceiverGuideWord t) (old : G₀.old.E) (s : ℝ) :
    U.charge.bounded (forward 1 s) ((flightReceiverGuideRow G₀ dates n hR hgap).physical old) =
      forward 1 s n.carrierPrice • (flightReceiverGuideRow G₀ (fun u => dates u + s) n hR hgap).physical
        (G₀.oldFock.price.bounded (forward 1 s) old) := by
  let a := G₀.oldFock.price.bounded (forward 1 s) old
  let w := G₀.freshFock.price.bounded (forward 1 s) (flightReceiverGuideRow G₀ dates n hR hgap).fresh
  let β := ∏ i : Fin n.counts.totalDegree, cis (s * price t (n.slotEquiv i).1.1)
  let α := forward 1 s n.carrierPrice
  rw [flightReceiverGuideRow_retime hR hgap]
  unfold FlightFreshGuideWave.physical
  rw [G₀.absolute]
  change G₀.split.pair a w = α • G₀.split.pair a (β • w)
  change (pairWith (swapLegs G₀.split) a) w = α • (pairWith (swapLegs G₀.split) a) (β • w)
  rw [map_smul, smul_smul, mul_comm α β, receiverCarrier_mul_forward, one_smul]

private theorem receiverForward_add (s a b : ℝ) :
    forward 1 s a * forward 1 s b = forward 1 s (a + b) := by
  simp only [forward, div_one, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_add]
  congr 1
  ring

/-- Stock and the loan bit contribute only their original scalar price.
The digit stays fixed, the physical old and rest factors evolve independently,
and the full fresh guide row retimes without changing its modal occupations. -/
theorem reachedReceiverStock_free (G₀ : Guides U oldModes oldCount)
    (hgap : 1 < guideWidth d R * gap d R) (tail : FlightReceiverGuideWord t)
    (old : G₀.old.E) (rest : J.rest.E) (dates : t.Port → ℝ) (z : ReachedPacketLabel t ι)
    (s : ℝ) (armed loanBit : Bool) :
    E.charges.bounded (forward 1 s) (Z.sector armed loanBit z.stock
      (reachedReceiverSpectator (hR := hR) G₀ hgap tail old rest dates z)) =
    forward 1 s (stockPrice t loanBit z.stock + (z.receiverWord tail).carrierPrice) •
      Z.sector armed loanBit z.stock (reachedReceiverSpectator (hR := hR) G₀ hgap tail
        (G₀.oldFock.price.bounded (forward 1 s) old) (J.restCharge.bounded (forward 1 s) rest)
        (fun u => dates u + s) z) := by
  unfold reachedReceiverSpectator
  rw [J.freeSector, flightReceiverGuideRow_free (hR := hR) G₀ hgap]
  let a := G₀.oldFock.price.bounded (forward 1 s) old
  let w := (flightReceiverGuideRow G₀ (fun u => dates u + s) (z.receiverWord tail) hR hgap).physical a
  let r := J.restCharge.bounded (forward 1 s) rest
  let β := forward 1 s (z.receiverWord tail).carrierPrice
  change forward 1 s (stockPrice t loanBit z.stock) •
      Z.sector armed loanBit z.stock (J.slots.V z.digit ((pairWith J.split r) (β • w))) = _
  rw [map_smul, map_smul, map_smul, smul_smul, receiverForward_add]
  rfl

/-- The actual laboratory free group transports the written row with the
native guides retimed, common old/rest data evolved, and the independent
rotor wait applied after placement. The field orbit is kept exactly. -/
theorem reachedReceiverPlaced_free (pose : Frame E) (G₀ : Guides U oldModes oldCount)
    (hgap : 1 < guideWidth d R * gap d R) (tail : FlightReceiverGuideWord t)
    (old : G₀.old.E) (rest : J.rest.E) (dates : t.Port → ℝ) (z : ReachedPacketLabel t ι)
    (s : ℝ) (armed loanBit : Bool) (field : x.H.E) (rotor : E.frame.body.E) :
    E.kit.free (c.length * s) (placed E field (Z.sector armed loanBit z.stock
      (reachedReceiverSpectator (hR := hR) G₀ hgap tail old rest dates z)) rotor) =
    forward 1 s (stockPrice t loanBit z.stock + (z.receiverWord tail).carrierPrice) •
      placedRotorWait E s (placed E (x.wait (c.length * s) field)
        (Z.sector armed loanBit z.stock (reachedReceiverSpectator (hR := hR) G₀ hgap tail
          (G₀.oldFock.price.bounded (forward 1 s) old) (J.restCharge.bounded (forward 1 s) rest)
          (fun u => dates u + s) z)) rotor) := by
  let : IsProbabilityMeasure E.frame.μ := E.frame.uniform.1
  have hp : ∀ᵐ a ∂(volume.prod E.frame.μ), ∀ v,
      poseOp x a (pose.rotation a.2) (x.wait (c.length * s) v) =
        x.wait (c.length * s) (poseOp x a (pose.rotation a.2) v) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae pose.rotations] with a ha
    exact pose_wait_commutes a (pose.rotation a.2) ha (c.length * s)
  rw [kit_free_factor, placed, placed_fieldStock_pair pose _ _ hp]
  rw [reachedReceiverStock_free (hR := hR) G₀ hgap]
  let v := x.wait (c.length * s) field
  let a := forward 1 s (stockPrice t loanBit z.stock + (z.receiverWord tail).carrierPrice)
  let w := Z.sector armed loanBit z.stock (reachedReceiverSpectator (hR := hR) G₀ hgap tail
    (G₀.oldFock.price.bounded (forward 1 s) old) (J.restCharge.bounded (forward 1 s) rest)
    (fun u => dates u + s) z)
  let A := pairWith E.extras rotor
  let B := pairWith (swapLegs E.kit.split) v
  change placedRotorWait E s (E.placed (B (A (a • w)))) =
    a • placedRotorWait E s (E.placed (B (A w)))
  rw [map_smul, map_smul, map_smul, map_smul]

end QG.Scalar.Records
