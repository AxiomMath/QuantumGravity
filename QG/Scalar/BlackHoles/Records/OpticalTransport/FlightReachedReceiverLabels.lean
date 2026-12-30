import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReceiverGuideChart

/-! Follow the resolved receiver tail through the literal scheduled labels. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank
open QG.Canonical.GuideOffset (Mode)
open FlightJointGuideOccupation (writtenGuideWord)

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {ι : Type} {H : Harmonics} {δ : ℝ}
variable {E : Base x d R} {T : Ports E t} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
variable {J : Registers Z U counter digit} {A : ScheduledFlightOpenings L J H δ guide}
variable {u : t.Port} {hR : 0 < R}

/-- Keep the supplied mode-resolved tail while writing the literal active
occupation of every reached packet label. -/
def ReachedPacketLabel.receiverWord (z : ReachedPacketLabel t ι) (tail : FlightReceiverGuideWord t) :
    FlightReceiverGuideWord t :=
  fun u m => if m = 0 then z.guideCount u else tail u m

@[simp] theorem ReachedPacketLabel.receiverWord_zero (z : ReachedPacketLabel t ι)
    (tail : FlightReceiverGuideWord t) (v : t.Port) : z.receiverWord tail v 0 = z.guideCount v :=
  ite_eq_left rfl

theorem ReachedPacketLabel.receiverWord_counts (z : ReachedPacketLabel t ι)
    (tail : FlightReceiverGuideWord t) (h : ∀ v, (tail.counts v).2 = z.guideTail v) :
    (z.receiverWord tail).counts = writtenGuideWord z := by
  funext v
  apply Prod.ext
  · exact z.receiverWord_zero tail v
  · change (∑ m ∈ Finset.univ.erase 0, z.receiverWord tail v m) = z.guideTail v
    rw [← h v]
    apply Finset.sum_congr rfl
    intro m hm
    exact ite_eq_right (Finset.ne_of_mem_erase hm)

@[simp] theorem ReachedPacketLabel.receiverWord_onRow (z : ReachedPacketLabel t ι)
    (tail : FlightReceiverGuideWord t) (v : t.Port) (k : ℕ) :
    (z.onRow v k).receiverWord tail = z.receiverWord tail := rfl

@[simp] theorem ReachedPacketLabel.receiverWord_launch (z : ReachedPacketLabel t ι)
    (tail : FlightReceiverGuideWord t) {v : t.Port} {q : ℝ}
    (opening : Opening x H L v q 1 δ) (i : ι) :
    (z.launch opening i).receiverWord tail = z.receiverWord tail := rfl

@[simp] theorem ReachedPacketLabel.receiverWord_relay (z : ReachedPacketLabel t ι)
    (tail : FlightReceiverGuideWord t) (v : t.Port) (j : Fin (relays d R)) :
    (z.relay v j).receiverWord tail = z.receiverWord tail := rfl

theorem ReachedPacketLabel.receiverWord_read (z : ReachedPacketLabel t ι)
    (tail : FlightReceiverGuideWord t) {v : t.Port} {q : ℝ}
    (opening : Opening x H L v q 4 δ) (i : ι) :
    (z.read opening i).receiverWord tail =
      (z.receiverWord tail).putActive v ((z.read opening i).guideCount v) := by
  funext w m
  by_cases hm : m = 0
  · subst m
    by_cases hw : w = v
    · subst w
      simp [FlightReceiverGuideWord.putActive]
    · simp only [FlightReceiverGuideWord.putActive, Prod.mk.injEq, hw, false_and, ite_false,
        ReachedPacketLabel.receiverWord_zero, ReachedPacketLabel.read, Function.update_of_ne hw]
  · simp only [FlightReceiverGuideWord.putActive, Prod.mk.injEq, hm, and_false, ite_false,
      ReachedPacketLabel.receiverWord]

theorem ScheduledPacketMove.target_tail (move : ScheduledPacketMove A u hR ι)
    (z : ReachedPacketLabel t ι) : (move.target z).guideTail = z.guideTail := by
  cases move <;> rfl

/-- The same resolved tail is valid in every coherent branch of the
original list of scheduled partial rotations. -/
theorem ScheduledPacketMove.coherentWords_tail (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι)) (z : ReachedPacketLabel t ι)
    {p : ℂ × ReachedPacketLabel t ι} (hp : p ∈ ScheduledPacketMove.coherentWords pose hm moves z) :
    p.2.guideTail = z.guideTail := by
  induction moves generalizing z p with
  | nil =>
      simp only [ScheduledPacketMove.coherentWords, List.foldr_nil, List.mem_singleton] at hp
      rw [hp]
  | cons move rest ih =>
      simp only [ScheduledPacketMove.coherentWords, List.foldr_cons, List.mem_append, List.mem_map] at hp
      obtain ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩ := hp
      · exact ih (p := p') z hp'
      · exact (ih (p := p') (move.target z) hp').trans (move.target_tail z)

/-- The actual scheduled path labels carry the native profile with their
own active counts and exactly their original whole-port tail totals. -/
theorem ScheduledPacketMove.coherentWords_receiverCounts (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι)) (z : ReachedPacketLabel t ι)
    (tail : FlightReceiverGuideWord t) (h : ∀ v, (tail.counts v).2 = z.guideTail v)
    {p : ℂ × ReachedPacketLabel t ι} (hp : p ∈ ScheduledPacketMove.coherentWords pose hm moves z) :
    (p.2.receiverWord tail).counts = writtenGuideWord p.2 := by
  apply ReachedPacketLabel.receiverWord_counts
  rw [ScheduledPacketMove.coherentWords_tail pose hm moves z hp]
  exact h

end QG.Scalar.Records
