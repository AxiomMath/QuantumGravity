import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReachedReceiverExpansion

/-! Exact guide seam on adjacent scheduled comparisons with different retiming anchors. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank
open QG.Canonical.OldExchange

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {ι : Type} {H : Harmonics} {δ : ℝ}
variable {E : Base x d R} {T : Ports E t} {P₀ : Tape} {D₀ : Receiver t L P₀}
variable {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
variable {J : Registers Z U counter digit} {A : ScheduledFlightOpenings L J H δ guide}
variable {u : t.Port} {hR : 0 < R}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

variable (G₀ : Guides U oldModes oldCount) (hgap : 1 < guideWidth d R * gap d R)
variable (tail : FlightReceiverGuideWord t) (old : G₀.old.E) (rest : J.rest.E)

/-- Retiming a cell's guide spectator uses the original free group and the
literal product of all occupied carrier phases. -/
def reachedReceiverRetimedSpectator (dates : t.Port → ℝ) (s : ℝ)
    (z : ReachedPacketLabel t ι) : Z.spectators.E :=
  let n := z.receiverWord tail
  let B := flightReceiverGuideRow G₀ dates n hR hgap
  let phase := ∏ i : Fin n.counts.totalDegree, cis (s * price t (n.slotEquiv i).1.1)
  let fresh := phase • G₀.freshFock.price.bounded (forward 1 s) B.fresh
  J.slots.V z.digit (J.split.pair (G₀.split.pair old fresh) rest)

theorem reachedReceiverRetimedSpectator_eq (dates : t.Port → ℝ) (s : ℝ)
    (z : ReachedPacketLabel t ι) :
    reachedReceiverRetimedSpectator (hR := hR) G₀ hgap tail old rest dates s z =
      reachedReceiverSpectator (hR := hR) G₀ hgap tail old rest (fun v => dates v + s) z := by
  exact congrArg (fun g => J.slots.V z.digit (J.split.pair g rest))
    (flightReceiverGuideRow_retime hR hgap G₀ dates (z.receiverWord tail) old s).symm

section Housing

variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C : ℝ} {G : Housing M d R s₀ C δ} [Fintype ι]

def reachedReceiverRetimedState (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (dates : t.Port → ℝ) (s : ℝ) (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι))
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label)
    (z : ReachedPacketLabel t ι) (rotor : E.frame.body.E) : E.kit.H.E :=
  reachedPacketCoherentState S P pose hm moves ha hl k z
    (reachedReceiverRetimedSpectator (hR := hR) G₀ hgap tail old rest dates s) rotor

theorem reachedReceiverRetimedState_eq (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (dates : t.Port → ℝ) (s : ℝ) (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι))
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label)
    (z : ReachedPacketLabel t ι) (rotor : E.frame.body.E) :
    reachedReceiverRetimedState G₀ hgap tail old rest S P dates s pose hm moves ha hl k z rotor =
      reachedReceiverCoherentState G₀ hgap tail old rest S P (fun v => dates v + s)
        pose hm moves ha hl k z rotor := by
  unfold reachedReceiverRetimedState reachedReceiverCoherentState
  exact congrArg (fun spect => reachedPacketCoherentState S P pose hm moves ha hl k z spect rotor)
    (funext (reachedReceiverRetimedSpectator_eq G₀ hgap tail old rest dates s))

/-- Calendar cells may use different retiming references. At the same
physical dates, their guide retimings agree on the whole placed coherent
state. Beginning and ending a scheduled pulse gives the respective
literal incoming and outgoing labels at that common seam. -/
theorem reachedReceiverRetimedState_seam (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (dates₀ dates₁ : t.Port → ℝ) (s₀' s₁' : ℝ)
    (hdates : ∀ v, dates₀ v + s₀' = dates₁ v + s₁')
    (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (move : ScheduledPacketMove A u hR ι) (moves : List (ScheduledPacketMove A u hR ι))
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label)
    (z : ReachedPacketLabel t ι) (rotor : E.frame.body.E) :
    (move.date = (move.pulse pose hm).first →
      reachedReceiverRetimedState G₀ hgap tail old rest S P dates₀ s₀' pose hm (move :: moves)
        ha hl k z rotor =
      reachedReceiverRetimedState G₀ hgap tail old rest S P dates₁ s₁' pose hm moves ha hl k z rotor) ∧
    (move.date = (move.pulse pose hm).last →
      reachedReceiverRetimedState G₀ hgap tail old rest S P dates₀ s₀' pose hm (move :: moves)
        ha hl k z rotor =
      reachedReceiverRetimedState G₀ hgap tail old rest S P dates₁ s₁' pose hm moves ha hl k
        (move.target z) rotor) := by
  simp only [reachedReceiverRetimedState_eq, funext hdates]
  exact ⟨reachedReceiverCoherentState_first G₀ hgap tail old rest S P (fun v => dates₁ v + s₁')
      pose hm move moves ha hl k z rotor,
    reachedReceiverCoherentState_last G₀ hgap tail old rest S P (fun v => dates₁ v + s₁')
      pose hm move moves ha hl k z rotor⟩

end Housing

end QG.Scalar.Records
