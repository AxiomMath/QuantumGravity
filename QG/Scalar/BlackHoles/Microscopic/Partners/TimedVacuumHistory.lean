import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryColumns

/-! Finite occupied words for the ordinary vacuum-loaded walk.
The contact at visit `N` inserts the word at slot zero, which becomes
slot `-N` after undoing the common translation. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson QG.Canonical QG.Recognition
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic.TimedVacuumHistory

open StationaryFirstZeroTrace (passedWord passedWord_past)
open private visitSlotSpace_mono from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
open private historyWord from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryColumns

variable {c : Constants} (x : Realized c) (H : Harmonics)
  {s : IdleLaw.Setting} (d : Mesh s) (hs : 0 < spacing s)

private abbrev S := visitPhysicalSlot x H d hs
private abbrev B := visitFree d x

private def advance (N : ℕ) (f : Amp) : Amp := (visitFreeAmplitude (c := c) d)^[N] f

private theorem advance_valid (N : ℕ) {f : Amp} (hf : Amplitude f) :
    Amplitude (advance (c := c) d N f) := by
  induction N with
  | zero => exact hf
  | succ N ih =>
    rw [advance, Function.iterate_succ_apply']
    exact visitFreeAmplitude_valid d ih

private theorem coherent_advance (N : ℕ) {f : Amp} (hf : Amplitude f) :
    (B x d)^[N] (x.F.expVec f) = x.F.expVec (advance (c := c) d N f) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih]
    change B x d (x.F.expVec (advance (c := c) d N f)) =
      x.F.expVec ((visitFreeAmplitude (c := c) d)^[N + 1] f)
    rw [Function.iterate_succ_apply']
    exact visitFree_expVec d x _ (advance_valid d N hf)

include hs in
private theorem advance_pair (N : ℕ) (i : Bin) (a : ℤ) (f : Amp) :
    pairAmp (wave c H d i (a + N)) (advance (c := c) d N f) =
      pairAmp (wave c H d i a) f := by
  induction N with
  | zero => simp [advance]
  | succ N ih =>
    rw [advance, Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc,
      visitFreeAmplitude_pair d hs]
    exact ih

private theorem history_overlap_succ (N : ℕ) (u : ℕ → VisitSlotWord) (f : Amp)
    (hf : Amplitude f) :
    ⟪physicalHistory x H d hs (N + 1) u, x.F.expVec f⟫_ℂ =
      PartnerPorts.wordOverlap c H d (-(N : ℤ)) (u N).val f *
      ⟪physicalHistory x H d hs N u, x.F.expVec f⟫_ℂ := by
  rw [← inner_conj_symm, physicalHistory_coherent x H d hs (N + 1) u f hf,
    PartnerHistory.ordinaryOverlap, Finset.prod_range_succ, map_mul, starRingEnd_self_apply,
    ← PartnerHistory.ordinaryOverlap, ← physicalHistory_coherent x H d hs N u f hf,
    inner_conj_symm, mul_comm]

/-- The empty sequence starts with the actual Fock vacuum. -/
theorem initial (u : ℕ → VisitSlotWord) : physicalHistory x H d hs 0 u = x.F.o := by
  rw [physicalHistory, show historyWord u 0 = 0 by simp [historyWord],
    visitOccupationVector_zero, visitSectors_expVec x 0 zero_amplitude]
  rfl

/-- The physical column uses the words strictly before the stated horizon. -/
theorem column_congr (N : ℕ) {u v : ℕ → VisitSlotWord} (h : ∀ k < N, u k = v k) :
    physicalHistory x H d hs N u = physicalHistory x H d hs N v := by
  unfold physicalHistory historyWord
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

/-- A final vacuum record extends the horizon without changing the
interaction-picture column or moving any earlier date. -/
theorem column_pad (N : ℕ) (u : ℕ → VisitSlotWord) (hu : u N = visitVacuumWord) :
    physicalHistory x H d hs (N + 1) u = physicalHistory x H d hs N u := by
  have ht : Total (fun f : ValidAmp => x.F.expVec f.val) := by
    rw [totalSpan, coherent_range]
    exact x.F.total
  apply eqByTotal ht
  rintro ⟨f,hf⟩
  apply (starRingEnd ℂ).injective
  change conj ⟪x.F.expVec f, physicalHistory x H d hs (N + 1) u⟫_ℂ =
    conj ⟪x.F.expVec f, physicalHistory x H d hs N u⟫_ℂ
  rw [inner_conj_symm, inner_conj_symm, history_overlap_succ x H d hs N u f hf, hu]
  simp [PartnerPorts.wordOverlap]

/-- The physical history with its common free translation still applied. -/
def inPast (N : ℕ) (u : ℕ → VisitSlotWord) : x.H.E :=
  (B x d)^[N] (physicalHistory x H d hs N u)

private theorem iterate_inner (N : ℕ) (v w : x.H.E) :
    ⟪(B x d)^[N] v, (B x d)^[N] w⟫_ℂ = ⟪v,w⟫_ℂ := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (B x d).inner_map_map, ih]

private theorem forward_inverse (N : ℕ) (v : x.H.E) :
    (B x d)^[N] ((B x d).symm^[N] v) = v :=
  (show Function.LeftInverse (B x d) (B x d).symm from (B x d).apply_symm_apply).iterate N v

/-- Inserting a word in the fresh slot extends the exact timed field,
including when the word is vacuum. -/
theorem insert (N : ℕ) (u : ℕ → VisitSlotWord) (w : (S x H d hs).rem.E)
    (hw : (S x H d hs).V visitVacuumWord w = inPast x H d hs N u) :
    (S x H d hs).V (u N) w = (B x d)^[N] (physicalHistory x H d hs (N + 1) u) := by
  let g := (S x H d hs).V (u N) w
  have he : (B x d).symm^[N] g = physicalHistory x H d hs (N + 1) u := by
    have ht : Total (fun f : ValidAmp => x.F.expVec f.val) := by
      rw [totalSpan, coherent_range]
      exact x.F.total
    apply eqByTotal ht
    rintro ⟨f,hf⟩
    change ⟪x.F.expVec f, (B x d).symm^[N] g⟫_ℂ = _
    apply (starRingEnd ℂ).injective
    rw [inner_conj_symm, inner_conj_symm, ← iterate_inner x d N ((B x d).symm^[N] g),
      forward_inverse x d N, coherent_advance x d N hf, history_overlap_succ x H d hs N u f hf]
    change ⟪(S x H d hs).V (u N) w, x.F.expVec (advance (c := c) d N f)⟫_ℂ = _
    rw [visitSlot_allocation, hw]
    unfold inPast
    rw [← coherent_advance x d N hf, iterate_inner x d N]
    congr 1
    unfold insertions PartnerPorts.wordOverlap
    apply Finsupp.prod_congr
    intro i _
    rw [show (0 : ℤ) = -(N : ℤ) + N by omega, advance_pair H d hs]
    exact advance_valid d N hf
  simpa only [forward_inverse] using congrArg (fun v => (B x d)^[N] v) he

/-- After the contact the common translation places the new record in the
positive past of the next visit. -/
theorem passed (N : ℕ) (u : ℕ → VisitSlotWord) (w : (S x H d hs).rem.E)
    (hw : (S x H d hs).V visitVacuumWord w = inPast x H d hs N u) :
    passedWord x H hs (u N) w = inPast x H d hs (N + 1) u := by
  rw [passedWord, insert x H d hs N u w hw, inPast, Function.iterate_succ_apply']

/-- Each finite physical record leaves the next input slot empty. -/
theorem positive_past (N : ℕ) (u : ℕ → VisitSlotWord) :
    inPast x H d hs N u ∈ visitSlotSpace x H d (1 ≤ ·) := by
  induction N with
  | zero =>
    rw [inPast, Function.iterate_zero_apply, initial x H d hs]
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    exact ⟨0, zero_amplitude, fun i _ => by simp [pairAmp], (visitSectors_expVec x 0 zero_amplitude).symm⟩
  | succ N ih =>
    have hv := visitSlotSpace_mono x H d (show ∀ n : ℤ, 1 ≤ n → n ≠ 0 from fun n hn => by omega) ih
    change inPast x H d hs N u ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) at hv
    rw [← visitSlotSpace_vacuum x H d hs] at hv
    obtain ⟨w,hw⟩ := hv
    rw [← passed x H d hs N u w hw]
    exact passedWord_past x H hs (u N) w (hw.symm ▸ ih)

/-- The same finite record can be used as the vacuum-slot input on the next visit. -/
theorem has_vacuum_slot (N : ℕ) (u : ℕ → VisitSlotWord) :
    ∃ w : (S x H d hs).rem.E, (S x H d hs).V visitVacuumWord w = inPast x H d hs N u := by
  have hv : inPast x H d hs N u ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) :=
    visitSlotSpace_mono x H d (show ∀ n : ℤ, 1 ≤ n → n ≠ 0 from fun n hn => by omega)
      (positive_past x H d hs N u)
  rwa [← visitSlotSpace_vacuum x H d hs] at hv

end QG.Scalar.Microscopic.TimedVacuumHistory
