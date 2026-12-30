import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictOrderedFrontier
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerHistoryMean

/-! The timed ordinary counts and ordered packed output of a retained history. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson QG.Canonical QG.Recognition
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic.PhysicalStrictHistoryIncident

open PhysicalStrictSectionGram
  (strictWords readStrictWords timedWordProjection timedWord_bin_allocated)
open QG.Scalar.Evaporation.ClockEntangledMean (GridWord)
open PhysicalStrictInstalledMenu (FrontierClock)
open PhysicalStrictOmission (History HistoryAt histories frontier extend mem_frontier_succ pathAt_history)
open private TimedBin historySlot historyWord historyMode historyMode_valid historyMode_gram
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryColumns
open private combinedVector combinedVector_packet combinedOccupation partnerTimedWord
  partnerTimedWord_support visitPositiveOccupation_apply from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerHistoryMean
open private partnerCoefficients partnerCoefficients_support ordinary_eq_zero
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerOutgoingFrame
open private center_mem_partnerPort from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAppend
open private slotModeWave slotModeWave_valid slotModeWave_gram slotCoordinates coordinateProjection_apply
  from QG.Scalar.BlackHoles.Evaporation.Observations.SlotNumberRead
open private visitRemainder modeInclusion_apply occupationVacuum occupationProduct
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

set_option autoImplicit false
set_option maxHeartbeats 400000

private theorem strictWords_ne_zero {J : Finset ℕ} {u t : J}
    (p : StrictMixerPath GridWord u t) : ∀ a ∈ strictWords p, a ≠ 0 := by
  induction p with
  | nil => simp [strictWords]
  | @snoc v t p h a ih =>
    intro w hw
    rcases List.mem_cons.mp hw with hw | hw
    · subst w
      intro hz
      have he := a.property.2
      rw [hz, show index (0 : IdleLaw.Word) = 0 by simp [index], Nat.sub_zero] at he
      exact (ne_of_lt h) (Subtype.ext he.symm)
    · exact ih w hw

/-- The original ordinary history in physical slot order, with zero
outside its finite duration. -/
def timedWords {J : Finset ℕ} {u t : J} (p : StrictMixerPath GridWord u t) (k : ℕ) : IdleLaw.Word :=
  ((strictWords p).reverse[k]?).getD 0

/-- Reading the actual finite sequence backwards recovers the exact
canonical strict path. -/
theorem read_timedWords {J : Finset ℕ} {u t : J} (p : StrictMixerPath GridWord u t) :
    readStrictWords (strictWords p).length (timedWords p) = strictWords p := by
  have hmap : (List.range (strictWords p).length).map (timedWords p) = (strictWords p).reverse := by
    apply List.ext_getElem
    · simp
    · intro k hk hk'
      simp only [List.getElem_map, List.getElem_range, timedWords, List.getElem?_eq_getElem hk',
        Option.getD_some]
  rw [readStrictWords, List.map_reverse, hmap, List.reverse_reverse, List.filter_eq_self.mpr]
  intro a ha
  simpa using strictWords_ne_zero p a ha

/-- Extending the horizon pads the timed history with vacuum words. -/
theorem read_timedWords_of_le {J : Finset ℕ} {u t : J} (p : StrictMixerPath GridWord u t)
    {N : ℕ} (hN : (strictWords p).length ≤ N) :
    readStrictWords N (timedWords p) = strictWords p := by
  let L := (strictWords p).length
  have he : N = L + (N - L) := by dsimp [L]; omega
  have hzero : ∀ k, L ≤ k → timedWords p k = 0 := by
    intro k hk
    unfold timedWords
    rw [List.getElem?_eq_none (by simpa [L] using hk)]
    rfl
  unfold readStrictWords
  rw [he, List.range_add, List.reverse_append, List.map_append, List.filter_append]
  have hblank : (((List.range (N - L)).map (L + ·)).reverse.map (timedWords p)).filter (· ≠ 0) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨hm, hn⟩ := List.mem_filter.mp ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hk)
    exact (of_decide_eq_true hn) (hzero _ (Nat.le_add_right L j))
  rw [hblank, List.nil_append]
  exact read_timedWords p

private theorem frontier_length_le {s : IdleLaw.Setting} {d : Mesh s}
    {J : Finset ℕ} (D : Allocation d) {u : J} (stop : History u → Prop)
    (N : ℕ) (p q : History u) (hq : q ∈ frontier D stop N p) :
    (strictWords q.2).length ≤ (strictWords p.2).length + N := by
  induction N generalizing p with
  | zero =>
    have he : q = p := Finset.mem_singleton.mp hq
    subst q
    simp
  | succ N ih =>
    rcases (mem_frontier_succ D stop N p q).mp hq with ⟨_, rfl⟩ | ⟨_, e, hq⟩
    · omega
    · have h := ih (extend D p e) hq
      change (strictWords q.2).length ≤ (e.val.val :: strictWords p.2).length + N at h
      simp only [List.length_cons] at h
      omega

variable {s : IdleLaw.Setting} {d : Mesh s} {D : Allocation d} {J : Finset ℕ}
  {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}

private theorem path_length_le (P : FrontierClock D J frame fibre)
    (j : QG.Scalar.Evaporation.ClockTest) (t : J) (i : HistoryAt P.family t) :
    (strictWords (P.path j t i)).length ≤ P.depth := by
  let q : History P.start := ⟨t, P.path j t i⟩
  have hq : q ∈ P.family := by
    change (⟨t, PhysicalStrictOmission.pathAt i⟩ : History P.start) ∈ P.family
    rw [pathAt_history]
    exact i.val.property
  simpa only [q, strictWords, List.length_nil, zero_add] using
    frontier_length_le D P.stop P.depth ⟨P.start, .nil⟩ q hq

/-- The canonical frontier depth suffices for the complete timed record
of every history and every comparison window. -/
theorem read_frontier_timedWords (P : FrontierClock D J frame fibre)
    (j : QG.Scalar.Evaporation.ClockTest) (t : J) (i : HistoryAt P.family t) :
    readStrictWords P.depth (timedWords (P.path j t i)) = strictWords (P.path j t i) :=
  read_timedWords_of_le _ (path_length_le P j t i)

/-- The physical positive-slot occupation underlying the timed word.
The original allocation proves that every occupied bin is positive. -/
def visitWords (P : FrontierClock D J frame fibre)
    (t : J) (i : HistoryAt P.family t) (k : ℕ) : VisitSlotWord :=
  if hk : k < P.depth then
    ⟨timedWords (P.path .oldOutput t i) k, fun b hb => by
      obtain ⟨v, hv⟩ := timedWord_bin_allocated P .oldOutput
        (read_frontier_timedWords P .oldOutput t i) hk hb
      exact ((D.bands v.val b).mp hv).1⟩
  else visitVacuumWord

theorem visitWords_val (P : FrontierClock D J frame fibre)
    (t : J) (i : HistoryAt P.family t) (k : ℕ) :
    (visitWords P t i k).val = timedWords (P.path .oldOutput t i) k := by
  unfold visitWords
  split
  · rfl
  · rename_i hk
    symm
    unfold timedWords
    rw [List.getElem?_eq_none]
    · rfl
    · rw [List.length_reverse]
      exact (path_length_le P .oldOutput t i).trans (Nat.le_of_not_gt hk)

private def timedEmbedding : QG.Scalar.Evaporation.SlotMode ↪ TimedBin where
  toFun q := (q.2, -(q.1 : ℤ))
  inj' := fun _ _ h => Prod.ext (Int.ofNat.inj (neg_injective (congrArg Prod.snd h))) (congrArg Prod.fst h)

private def slotEmbedding (k : ℕ) : VisitPositiveBin ↪ QG.Scalar.Evaporation.SlotMode where
  toFun i := (k, i)
  inj' := fun _ _ h => congrArg Prod.snd h

private def counts (N : ℕ) (words : ℕ → VisitSlotWord) : QG.Scalar.Evaporation.SlotMode →₀ ℕ :=
  ∑ k ∈ Finset.range N, (visitPositiveOccupation (words k)).embDomain (slotEmbedding k)

private theorem counts_embDomain (N : ℕ) (words : ℕ → VisitSlotWord) :
    (counts N words).embDomain timedEmbedding = historyWord words N := by
  change Finsupp.embDomain.addMonoidHom timedEmbedding (counts N words) = _
  simp only [counts, historyWord, map_sum, Finsupp.embDomain.addMonoidHom_apply]
  exact Finset.sum_congr rfl (fun k _ =>
    (Finsupp.embDomain_trans_apply (visitPositiveOccupation (words k)) (slotEmbedding k) timedEmbedding).symm)

private theorem counts_apply (N : ℕ) (words : ℕ → VisitSlotWord) {q : QG.Scalar.Evaporation.SlotMode} (hq : q.1 < N) :
    counts N words q = (words q.1).val q.2.val := by
  rw [counts, Finsupp.finsetSum_apply, Finset.sum_eq_single q.1]
  · exact (Finsupp.embDomain_apply_self (slotEmbedding q.1) _ q.2).trans
      (visitPositiveOccupation_apply (words q.1) q.2)
  · intro k _ hk
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨i, hi⟩
    exact hk (congrArg Prod.fst hi)
  · exact fun h => False.elim (h (Finset.mem_range.mpr hq))

local instance : DecidableEq QG.Scalar.Evaporation.SlotMode := QG.Scalar.Evaporation.instDecidableEqSlotMode

section Number

variable {c : Constants} (x : Realized c) {s : IdleLaw.Setting}
  (H : Harmonics) (d : Mesh s) (hs : 0 < spacing s)

private def slotVector (a : QG.Scalar.Evaporation.SlotMode →₀ ℕ) : x.H.E :=
  visitOccupationVector (visitSectors x) (slotModeWave c H d)
    (slotModeWave_valid c H d hs) (slotModeWave_gram c H d hs) a

private theorem slotVector_eq_historyMode (a : QG.Scalar.Evaporation.SlotMode →₀ ℕ) :
    slotVector x H d hs a = visitOccupationVector (visitSectors x) (historyMode (c := c) H d)
      (historyMode_valid (c := c) H d hs) (historyMode_gram (c := c) H d hs) (a.embDomain timedEmbedding) := by
  have htotal : Total (fun f : ValidAmp => x.F.expVec f.val) := by
    rw [totalSpan, coherent_range]
    exact x.F.total
  apply eqByTotal htotal
  rintro ⟨f, hf⟩
  rw [slotVector, ← visitSectors_expVec x f hf,
    visitOccupationVector_coherent _ _ _ _ f hf, visitOccupationVector_coherent _ _ _ _ f hf]
  unfold visitOccupationCoefficient occupationProduct
  rw [Finsupp.prod_embDomain]
  rfl

private theorem slotVector_fixed (a : QG.Scalar.Evaporation.SlotMode →₀ ℕ) (test : Set QG.Scalar.Evaporation.SlotMode) (n : QG.Scalar.Evaporation.SlotMode → ℕ)
    (h : ∀ q ∈ test, a q = n q) :
    QG.Scalar.Evaporation.slotNumberProjection x H d hs test n (slotVector x H d hs a) = slotVector x H d hs a := by
  apply (slotCoordinates x H d hs).injective
  apply lp.ext
  funext m
  unfold QG.Scalar.Evaporation.slotNumberProjection
  rw [coordinateProjection_apply]
  let r : (visitRemainder (slotModeWave c H d) (visitSectors x)).E :=
    occupationVacuum (visitSectors x) (slotModeWave c H d)
      (slotModeWave_valid c H d hs) (slotModeWave_gram c H d hs)
  let T := slotCoordinates x H d hs
  have hmodes : slotVector x H d hs a = T.symm (lp.single 2 a r) :=
    modeInclusion_apply _ _ _ _ a r
  have hcoord : T (slotVector x H d hs a) = lp.single 2 a r :=
    (congrArg T hmodes).trans (T.apply_symm_apply _)
  change (if ∀ q ∈ test, m q = n q then T (slotVector x H d hs a) m else 0) =
    T (slotVector x H d hs a) m
  rw [hcoord]
  by_cases hm : m = a
  · subst m
    exact ite_eq_left h
  · rw [lp.single_apply_ne _ _ _ hm]
    split_ifs <;> rfl

/-- A literal ordinary Fock history has its actual word count in every
tested mode of the visited slots. -/
theorem ordinaryHistory_word_fixed (N : ℕ) (words : ℕ → VisitSlotWord)
    (test : Set QG.Scalar.Evaporation.SlotMode) (htest : ∀ q ∈ test, q.1 < N) :
    timedWordProjection (d := d) x H hs test (fun k => (words k).val)
      (physicalHistory x H d hs N words) = physicalHistory x H d hs N words := by
  have hv : slotVector x H d hs (counts N words) = physicalHistory x H d hs N words := by
    rw [slotVector_eq_historyMode, counts_embDomain, physicalHistory]
  rw [← hv]
  exact slotVector_fixed x H d hs _ _ _ (fun q hq => counts_apply _ _ (htest q hq))

end Number

section Delivery

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier} {s : IdleLaw.Setting}
  {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  (P : PartnerPorts.Data x H F d D) {K : Hilbert} (split : Split x.H x.H K)

private theorem deliveredVector_fixed (N : ℕ) (words : ℕ → VisitSlotWord) (a : ℕ)
    (p : IdleLaw.Word) (hp : p ∈ P.usedWords) (test : Set QG.Scalar.Evaporation.SlotMode)
    (htest : ∀ q ∈ test, q.1 < N ∧ q.2.val.2 ∉ P.lines) :
    timedWordProjection (d := d) x H P.spacingPositive test (fun k => (words k).val)
      (combinedVector P N words a p) = combinedVector P N words a p := by
  let added := (visitPositiveOccupation ⟨p, partnerUsedWords_positive P p hp⟩).embDomain (slotEmbedding a)
  have hadd : added.embDomain timedEmbedding = partnerTimedWord P a p := by
    rw [partnerTimedWord, dite_eq_left hp, ← Finsupp.embDomain_trans_apply]
    rfl
  have hv : slotVector x H d P.spacingPositive (counts N words + added) = combinedVector P N words a p := by
    rw [slotVector_eq_historyMode, Finsupp.embDomain_add, counts_embDomain N words, hadd]
    rfl
  rw [← hv]
  apply slotVector_fixed
  intro q hq
  have hz : added q = 0 := by
    by_contra hne
    have hc : (added.embDomain timedEmbedding) (timedEmbedding q) ≠ 0 :=
      (Finsupp.embDomain_apply_self timedEmbedding added q).symm ▸ hne
    rw [hadd] at hc
    exact (htest q hq).2 (partnerTimedWord_support P a p (Finsupp.mem_support_iff.mpr hc)).2
  rw [Finsupp.add_apply, hz, add_zero, counts_apply N words (htest q hq).1]

/-- Including the delivery visit, every partner branch retains the same
ordinary timed word on the tested unreserved modes. -/
theorem partnerHistory_word_fixed (N : ℕ) (words : ℕ → VisitSlotWord)
    (hwords : ∀ k < N, PartnerWalk.disjointLines P (words k).val)
    (a : ℕ) (j : D.Index) (test : Set QG.Scalar.Evaporation.SlotMode)
    (htest : ∀ q ∈ test, q.1 < N ∧ q.2.val.2 ∉ P.lines) :
    timedWordProjection (d := d) x H P.spacingPositive test (fun k => (words k).val)
      (physicalPartnerHistory P split P.spacingPositive N words a j) =
      physicalPartnerHistory P split P.spacingPositive N words a j := by
  rw [combinedVector_packet P K split N words hwords]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  exact Finset.sum_congr rfl fun p hp => congrArg (fun v => (partnerCoefficients P j) p • v)
    (deliveredVector_fixed P N words a p (partnerCoefficients_support P j hp) test htest)


/-- Tests of the literal ordinary ports during the given horizon.
The partner delivery lines are untested spectators. -/
def ordinaryModes (lines : Finset ℕ) (N : ℕ) : Set QG.Scalar.Evaporation.SlotMode :=
  {q | q.1 < N ∧ q.2.val.2 ∉ lines}

variable {A : Allocation d} {J : Finset ℕ} {frame : Measure Mat3}
  {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert} (C : FrontierClock A J frame fibre)

/-- Each occupied ordinary bin of a separated physical history lies
in the physical tested set, including at the delivery visit. -/
theorem frontier_ordinary_test_support (t : J) (i : HistoryAt C.family t)
    (hwords : ∀ k < C.depth, PartnerWalk.disjointLines P (visitWords C t i k).val)
    {k : ℕ} (hk : k < C.depth) {b : Bin}
    (hb : b ∈ (timedWords (C.path .oldOutput t i) k).support) :
    ∃ hp : 0 < b.2, (k, ⟨b, hp⟩) ∈ ordinaryModes P.lines C.depth := by
  rw [← visitWords_val] at hb
  refine ⟨(visitWords C t i k).property b hb, hk, ?_⟩
  intro hline
  have hdis := hwords k hk b hb b.2 hline
  exact Set.disjoint_left.mp hdis (center_mem_partnerPort (d := d) b.2)
    (center_mem_partnerPort (d := d) b.2)

/-- The original body debits determine the unique delivery slot when
the history starts above and ends at or below the partner threshold. -/
theorem frontier_delivery_unique (hs : 0 < spacing s) (t : J) (i : HistoryAt C.family t) (level : ℕ → ℕ)
    (hstep : ∀ k < C.depth, level (k + 1) + index (timedWords (C.path .oldOutput t i) k) = level k)
    (hstart : threshold s < IdleLaw.mass s (level 0))
    (hend : IdleLaw.mass s (level C.depth) ≤ threshold s) :
    ∃! k : Fin C.depth, PartnerWalk.crossing s (level k.val) (level (k.val + 1)) := by
  obtain ⟨k, ⟨hk, hb, ha⟩, hu⟩ :=
    PartnerHistory.firstCrossing hstep hs.le hstart hend
  exact ⟨⟨k, hk⟩, ⟨hb, ha⟩, fun l hl => Fin.ext (hu l.val ⟨l.isLt, hl.1, hl.2⟩)⟩

/-- The physical incident history on the original field, using the
same ordinary slots whether the partner has been delivered or not. -/
def historyColumn (t : J) (i : HistoryAt C.family t)
    (delivery : Option (Fin C.depth × D.Index)) : x.H.E :=
  match delivery with
  | none => physicalHistory x H d P.spacingPositive C.depth (visitWords C t i)
  | some a => physicalPartnerHistory P split P.spacingPositive C.depth (visitWords C t i) a.1.val a.2

/-- The fixed physical word projection reads the actual ordinary
occupations of the history, even when the partner is delivered. -/
theorem historyColumn_word_fixed (t : J) (i : HistoryAt C.family t)
    (hwords : ∀ k < C.depth, PartnerWalk.disjointLines P (visitWords C t i k).val)
    (delivery : Option (Fin C.depth × D.Index)) :
    timedWordProjection (d := d) x H P.spacingPositive (ordinaryModes P.lines C.depth)
      (timedWords (C.path .oldOutput t i)) (historyColumn P split C t i delivery) =
      historyColumn P split C t i delivery := by
  have he := funext (visitWords_val C t i)
  rw [← he]
  cases delivery with
  | none =>
    exact ordinaryHistory_word_fixed x H d P.spacingPositive C.depth _ _ (fun _ hq => hq.1)
  | some a =>
    exact partnerHistory_word_fixed P split C.depth _ hwords a.1.val a.2 _ (fun _ hq => hq)

end Delivery


section Installed

open QG.Canonical.BH.IdleLaw (Opening Feed terminalMeasure)
open QG.Scalar.Integration (PhysicalPolygonReadData PackedTravellingCoefficients physicalPolygonPlaces_of_travelling)
open PhysicalPolygonResidualCoefficients (CoefficientIdentity coefficientIdentity_of_places)
open PhysicalStrictOrderedFrontier (Installed)
open PhysicalStrictPlacedIncident (terminalRead)
open PhysicalPolygonRead (jointCut)
open QG.Scalar.Evaporation.ClockFiniteColumns (BodyDim)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {L : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f L F} {s : IdleLaw.Setting}
  {P₀ : Opening B s} {b : Radius} {p : Body.Calibration b}
  (G : Feed p P₀) (K : PhysicalPolygonReadData P₀)

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

/-- The travelling coefficient comparison supplies the per-slot ordered
probe on the actual packed output, using its canonical installed focus. -/
theorem packed_ordered_probe (v : x.H.E) (packed : K.Slots)
    (h : PackedTravellingCoefficients K G v packed) (z : Slot) :
    CoefficientIdentity G v z (K.read.view z (K.insertion.put packed)) :=
  coefficientIdentity_of_places G K.read (physicalPolygonPlaces_of_travelling K G v packed h) z

variable {D : Allocation P₀.d} {J : Finset ℕ} {frame : Measure Mat3}
  {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert} (C : FrontierClock D J frame fibre)

local notation "Axes" => Fin (BodyDim (Opening.d P₀) (J := J) (FrontierClock.start C))
local notation "Output" => fun j => Lp (Hilbert.E (fibre j)) 2 (terminalMeasure frame)

/-- Supply the common output and ordered probes of all seven comparisons
from the original packed travelling incident construction. Routing,
reference and placement are inherited from the supplied frontier. -/
def ofPackedTravelling
    (slot : ∀ t, HistoryAt C.family t → Axes → Slot)
    (packed : ∀ t, HistoryAt C.family t → Axes → K.Slots)
    (travel : ∀ t i a, PackedTravellingCoefficients K G (G.bodies.axis C.start.val a) (packed t i a))
    (terminal : ∀ t, Fin (BodyDim P₀.d (J := J) t))
    (put : ∀ (j : QG.Scalar.Evaporation.ClockTest) (_ : J), x.H.E →L[ℂ] Output j)
    (H : Harmonics) (hs : 0 < spacing s)
    (charge : QG.Scalar.Evaporation.ClockTest → J → Set Four) (hcharge : ∀ j t, MeasurableSet (charge j t))
    (lines : Finset ℕ) : Installed G K D J frame fibre where
  start := C.start
  stop := C.stop
  depth := C.depth
  accept := C.accept
  spectator := C.spectator
  reference := C.reference
  place := C.place
  terminal := terminal
  put := put
  harmonics := H
  spacing_pos := hs
  charge := charge
  charge_measurable := hcharge
  modes := fun _ _ => ordinaryModes lines C.depth
  words t i := timedWords (C.path .oldOutput t i)
  slot := slot
  out t i a := K.insertion.put (packed t i a)
  ordered t i a := packed_ordered_probe G K _ _ (travel t i a) (slot t i a)

/-- The field-side equation needed to identify the packed slot with a placed physical exit,
before the measured cuts are applied. -/
def HistoryPlacement (place : Op x.H) (out v : x.H.E) (z : Slot) : Prop :=
  K.read.part z out = place v

/-- The remaining equation on a packed output compares precisely its
original inserted slot with the placed exit. -/
theorem historyPlacement_iff_slotInsertion (place : Op x.H) (packed : K.Slots)
    (v : x.H.E) (z : Slot) :
    HistoryPlacement K place (K.insertion.put packed) v z ↔
      K.insertion.slotInsertion z (packed z) = place v := by
  have h : K.insertion.put.toContinuousLinearMap.adjoint (K.insertion.put packed) = packed :=
    DFunLike.congr_fun K.insertion.put.adjoint_comp_self packed
  rw [HistoryPlacement, PhysicalOrderedSlotRealization.part_eq_slotInsertion, h]

/-- Transfer the remaining field placement through the original sequence
of cuts on the common slot and output, with no reordering. -/
theorem cut_eq_of_historyPlacement (I : Installed G K D J frame fibre)
    (place : Op x.H) (t : J) (i : HistoryAt I.frontier.family t)
    (a : Fin (BodyDim (Opening.d P₀) (J := J) I.start)) (v : x.H.E)
    (h : HistoryPlacement K place (I.out t i a) v (I.slot t i a)) (j : QG.Scalar.Evaporation.ClockTest) :
    I.cut j t i a =
      timedWordProjection (d := P₀.d) x I.harmonics I.spacing_pos (I.modes j t) (I.words t i)
        (jointCut (s := s) (I.charge_measurable j t) (place v)) :=
  congrArg (fun z => timedWordProjection (d := P₀.d) x I.harmonics I.spacing_pos
    (I.modes j t) (I.words t i) (jointCut (s := s) (I.charge_measurable j t) z)) h

/-- The measured section reads the placed physical exit under the same
field equation, in the original projection and read order. -/
theorem section_eq_of_historyPlacement (I : Installed G K D J frame fibre)
    (place : Op x.H) (t : J) (i : HistoryAt I.frontier.family t)
    (a : Fin (BodyDim (Opening.d P₀) (J := J) I.start)) (v : x.H.E)
    (h : HistoryPlacement K place (I.out t i a) v (I.slot t i a)) (j : QG.Scalar.Evaporation.ClockTest) :
    I.frontier.sections j t i a =
      terminalRead I.frontier j t (I.terminal t) (I.put j t)
        (timedWordProjection (d := P₀.d) x I.harmonics I.spacing_pos (I.modes j t) (I.words t i)
          (jointCut (s := s) (I.charge_measurable j t) (place v))) :=
  (I.frontier_section_eq j t i a).trans
    (congrArg (terminalRead I.frontier j t (I.terminal t) (I.put j t))
      (cut_eq_of_historyPlacement G K I place t i a v h j))

end Installed

end QG.Scalar.Microscopic.PhysicalStrictHistoryIncident
