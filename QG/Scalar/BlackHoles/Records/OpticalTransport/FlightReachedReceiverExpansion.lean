import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReachedReceiverLabels
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReceiverGuideRetime

/-! Actual scheduled coherent branches placed on the full native guide list. -/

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

/-- Place the actual digit together with the native full-mode guide row
and the same old guide and remaining registered vectors. -/
def reachedReceiverSpectator (dates : t.Port → ℝ) (z : ReachedPacketLabel t ι) : Z.spectators.E :=
  J.slots.V z.digit (J.split.pair
    ((flightReceiverGuideRow G₀ dates (z.receiverWord tail) hR hgap).physical old) rest)

/-- At a literal read date, the two resolved physical guide rows are
the original read columns with exactly the same physical remainder. -/
theorem reachedReceiverSpectator_read (dates : t.Port → ℝ) (v : t.Port) (q : ℝ)
    (hq : q ∈ Icc (relayReadFirst L v) (L.recv v)) (hdate : dates v = q)
    (i : ι) (z : ReachedPacketLabel t ι) (hold : ‖old‖ ≤ 1)
    (ht : ∀ w, (tail.counts w).2 = z.guideTail w) :
    let out := z.read (A.read v q hq) i
    let B := A.activeGuide v (dates v) (hdate.symm ▸ hq)
    ∃ rem : B.rem.E, B.remainder (z.guideTail v) rem = rem ∧
      reachedReceiverSpectator (hR := hR) G₀ hgap tail old rest dates z =
        J.slots.V z.digit (J.split.pair (B.V (z.guideCount v) rem) rest) ∧
      reachedReceiverSpectator (hR := hR) G₀ hgap tail old rest dates out =
        J.slots.V out.digit (J.split.pair (B.V (out.guideCount v) rem) rest) := by
  subst q
  let B := A.activeGuide v (dates v) hq
  let n := z.receiverWord tail
  let rem := guideZeroActiveRemainder B
    ((flightReceiverGuideRow G₀ dates (n.putActive v 0) hR hgap).physical old)
  have h := flightReceiverGuideColumn G₀ dates hR hgap old n B hold
  change B.remainder (n.counts v).2 rem = rem ∧
    (∀ k, B.V k rem = (flightReceiverGuideRow G₀ dates (n.putActive v k) hR hgap).physical old) at h
  refine ⟨rem, ?_, ?_, ?_⟩
  · have ht' : (n.counts v).2 = z.guideTail v :=
      congrArg (fun w : FlightGuideWord t => (w v).2) (z.receiverWord_counts tail ht)
    simpa only [ht'] using h.1
  · have hc := h.2 (z.guideCount v)
    have he : n.putActive v (z.guideCount v) = n := by
      rw [← z.receiverWord_zero tail v, FlightReceiverGuideWord.putActive_eq]
    rw [he] at hc
    exact congrArg (fun g => J.slots.V z.digit (J.split.pair g rest)) hc.symm
  · let out := z.read (A.read v (dates v) hq) i
    have hc := h.2 (out.guideCount v)
    change B.V (out.guideCount v) rem =
      (flightReceiverGuideRow G₀ dates ((z.receiverWord tail).putActive v (out.guideCount v)) hR hgap).physical
        old at hc
    rw [← z.receiverWord_read tail (A.read v (dates v) hq) i] at hc
    exact congrArg (fun g => J.slots.V out.digit (J.split.pair g rest)) hc.symm

section Housing

variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C : ℝ} {G : Housing M d R s₀ C δ} [Fintype ι]

/-- The original scheduled coherent packet state with its guide spectator
evaluated in the actual normalized native receiver list. -/
def reachedReceiverCoherentState (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (dates : t.Port → ℝ) (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι))
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label)
    (z : ReachedPacketLabel t ι) (rotor : E.frame.body.E) : E.kit.H.E :=
  reachedPacketCoherentState S P pose hm moves ha hl k z
    (reachedReceiverSpectator (hR := hR) G₀ hgap tail old rest dates) rotor

/-- The scheduled expansion keeps the literal path coefficient, digit,
stock and modal counts in every retained branch. -/
theorem reachedReceiverCoherentState_words (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (dates : t.Port → ℝ) (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι))
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label)
    (z : ReachedPacketLabel t ι) (hz : (z.onRow u k.val).total ≤ 2 * guard d R)
    (ht : ∀ v, (tail.counts v).2 = z.guideTail v) (rotor : E.frame.body.E) :
    let terms := ScheduledPacketMove.coherentWords pose hm moves z
    let cap (j : Fin terms.length) := (ScheduledPacketMove.coherentWords_row_total pose hm moves z k.val
      (List.get_mem terms j)).trans_le hz
    let row (j : Fin terms.length) := reachedPacketRow S P ha hl k (terms.get j).2 (cap j)
      (reachedReceiverSpectator (hR := hR) G₀ hgap tail old rest dates (terms.get j).2) rotor
    (∀ j : Fin terms.length, ((terms.get j).2.receiverWord tail).counts =
      FlightJointGuideOccupation.writtenGuideWord (terms.get j).2) ∧
    reachedReceiverCoherentState G₀ hgap tail old rest S P dates pose hm moves ha hl k z rotor =
      ∑ j : Fin terms.length, (terms.get j).1 • row j := by
  refine ⟨?_, reachedPacketCoherentState_words S P pose hm moves ha hl k z hz _ rotor⟩
  intro j
  exact ScheduledPacketMove.coherentWords_receiverCounts pose hm moves z tail ht (List.get_mem _ j)

/-- The active pulse contributes the same physical comparison as its
omission at the first seam, with the same dated native receiver list. -/
theorem reachedReceiverCoherentState_first (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (dates : t.Port → ℝ) (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (move : ScheduledPacketMove A u hR ι) (moves : List (ScheduledPacketMove A u hR ι))
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label)
    (z : ReachedPacketLabel t ι) (rotor : E.frame.body.E)
    (hq : move.date = (move.pulse pose hm).first) :
    reachedReceiverCoherentState G₀ hgap tail old rest S P dates pose hm (move :: moves) ha hl k z rotor =
      reachedReceiverCoherentState G₀ hgap tail old rest S P dates pose hm moves ha hl k z rotor := by
  unfold reachedReceiverCoherentState reachedPacketCoherentState
  exact ScheduledPacketMove.coherentBlend_first pose hm move moves _ z hq

/-- At the last seam the completed pulse is represented by the target
label, with its original digit and all resolved tail slots retained. -/
theorem reachedReceiverCoherentState_last (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (dates : t.Port → ℝ) (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (move : ScheduledPacketMove A u hR ι) (moves : List (ScheduledPacketMove A u hR ι))
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label)
    (z : ReachedPacketLabel t ι) (rotor : E.frame.body.E)
    (hq : move.date = (move.pulse pose hm).last) :
    reachedReceiverCoherentState G₀ hgap tail old rest S P dates pose hm (move :: moves) ha hl k z rotor =
      reachedReceiverCoherentState G₀ hgap tail old rest S P dates pose hm moves ha hl k (move.target z) rotor := by
  unfold reachedReceiverCoherentState reachedPacketCoherentState
  exact ScheduledPacketMove.coherentBlend_last pose hm move moves _ z hq

end Housing

end QG.Scalar.Records
