import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerOutgoingFrame

/-! The contact-slot record with or without the partner delivered on
that visit. The Gram identity controls coherent prefixes across both
cases without altering the original spectator. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson
open scoped Classical Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private partnerCoefficients partnerCoefficients_support partnerAppend_combination
  ordinary_eq_zero partner_address_positive slotWord_inner from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerOutgoingFrame
open private P_passedWord from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private slotProjection visitSlotSpace_mono from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
  {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (P : PartnerPorts.Data x H F d D)

private theorem usedWord_ne_zero {p : IdleLaw.Word} (hp : p ∈ P.usedWords) : p ≠ 0 := by
  intro h
  have hprice := P.price p hp
  rw [h] at hprice
  have hzero : mass s (index (0 : IdleLaw.Word)) = 0 := by simp [index, IdleLaw.mass]
  rw [hzero] at hprice
  exact (ne_of_gt d.allowed.2.2.2.2.2.2.2.2.1) hprice.symm

private theorem combined_word_ne_ordinary (ν η : PartnerWalk.Occupation)
    (hη : PartnerWalk.disjointLines P η.val) {p : IdleLaw.Word} (hp : p ∈ P.usedWords) :
    ν.val + p ≠ η.val := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (usedWord_ne_zero P hp)
  have hz := ordinary_eq_zero P hη (P.usedLines p hp i hi)
  intro he
  have hc := congrArg (fun w : IdleLaw.Word => w i) he
  rw [Finsupp.add_apply, hz] at hc
  exact (Finsupp.mem_support_iff.mp hi) (by omega)

variable (Y : Walk x H g)

/-- A newly delivered partner occupies a word distinguishable from
every separated ordinary word in that timed slot. -/
theorem partnerAppend_ordinary_inner (ν η : PartnerWalk.Occupation)
    (hη : PartnerWalk.disjointLines P η.val)
    (a : D.Index) (u v : Y.slot.rem.E) :
    ⟪PartnerWalk.append Y P a ν.val u, Y.slot.V η v⟫_ℂ = 0 := by
  rw [partnerAppend_combination]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := partnerCoefficients_support P a hp
  have hread : PartnerWalk.slotWord Y η.val v = Y.slot.V η v := by
    unfold PartnerWalk.slotWord
    rw [dite_eq_left η.property]
  rw [← hread, slotWord_inner Y (partner_address_positive P ν hp') η.property,
    ite_eq_right (combined_word_ne_ordinary P ν η hη hp'), mul_zero]

/-- The field immediately after a contact that either emits only the
ordinary word or appends the delivered partner as well. -/
def partnerRecordColumn (a : Option D.Index) (ν : PartnerWalk.Occupation)
    (u : Y.slot.rem.E) : x.H.E :=
  match a with
  | none => Y.slot.V ν u
  | some b => PartnerWalk.append Y P b ν.val u

/-- The exact one-slot Gram law for the two physical histories,
including different decisions to deliver at this visit. -/
theorem partnerRecordColumn_inner (u₀ : Y.slot.rem.E)
    (hu₀ : Y.slot.V PartnerWalk.vacuumWord u₀ = x.F.o)
    (a b : Option D.Index) (ν η : PartnerWalk.Occupation)
    (hν : PartnerWalk.disjointLines P ν.val) (hη : PartnerWalk.disjointLines P η.val)
    (u v : Y.slot.rem.E) :
    ⟪partnerRecordColumn P Y a ν u, partnerRecordColumn P Y b η v⟫_ℂ =
      if ν = η ∧ a = b then ⟪u,v⟫_ℂ else 0 := by
  cases a with
  | none =>
    cases b with
    | none =>
      by_cases he : ν = η
      · subst η
        simp [partnerRecordColumn, LinearIsometry.inner_map_map]
      · simpa [partnerRecordColumn, he] using Y.slot.orthogonal ν η he u v
    | some b =>
      simp only [partnerRecordColumn, reduceCtorEq, and_false, ite_false]
      rw [← inner_conj_symm, partnerAppend_ordinary_inner P Y η ν hν, map_zero]
  | some a =>
    cases b with
    | none =>
      simpa [partnerRecordColumn] using partnerAppend_ordinary_inner P Y ν η hη a u v
    | some b =>
      simpa [partnerRecordColumn] using partnerAppend_inner Y P u₀ hu₀ ν η hν hη a b u v

section PhysicalWalk

variable (hs : 0 < spacing s)
    (decay : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d g m ^ n‖) atTop (𝓝 0))

private abbrev stationaryWalk := physicalWalk x H d hs g decay
private abbrev Slot := (stationaryWalk (x := x) (H := H) hs decay).slot

/-- The actual record after its common free shift. -/
def partnerPassedWord (a : Option D.Index) (ν : PartnerWalk.Occupation)
    (u : (Slot (x := x) (H := H) hs decay).rem.E) : x.H.E :=
  visitFree d x (partnerRecordColumn P (stationaryWalk hs decay) a ν u)

/-- Both records leave the next contact in the original positive past. -/
theorem partnerPassedWord_past (a : Option D.Index) (ν : PartnerWalk.Occupation)
    (u : (Slot (x := x) (H := H) hs decay).rem.E)
    (hu : (Slot hs decay).V PartnerWalk.vacuumWord u ∈ visitSlotSpace x H d (1 ≤ ·)) :
    partnerPassedWord P hs decay a ν u ∈ visitSlotSpace x H d (1 ≤ ·) := by
  cases a with
  | none => exact StationaryFirstZeroTrace.passedWord_past x H hs ν u hu
  | some a =>
      change visitFree d x (PartnerWalk.append (stationaryWalk hs decay) P a ν.val u) ∈ _
      rw [partnerAppend_combination]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
      apply Submodule.sum_mem
      intro p hp
      apply Submodule.smul_mem
      have hsupp := partner_address_positive P ν (partnerCoefficients_support P a hp)
      rw [PartnerWalk.slotWord, dite_eq_left hsupp]
      exact StationaryFirstZeroTrace.passedWord_past x H hs ⟨ν.val + p,hsupp⟩ u hu

/-- The newest slot is empty exactly for the ordinary zero word with
no delivery. This refers to the fixed physical slot projection. -/
theorem partnerPassedWord_zeroSlot (a : Option D.Index) (ν : PartnerWalk.Occupation)
    (u : (Slot (x := x) (H := H) hs decay).rem.E) :
    slotProjection x H d (· ≠ 1) (partnerPassedWord P hs decay a ν u) =
      if ν = PartnerWalk.vacuumWord ∧ a = none then partnerPassedWord P hs decay a ν u else 0 := by
  cases a with
  | none =>
      simp only [eq_self, and_true]
      change slotProjection x H d (· ≠ 1) (StationaryFirstZeroTrace.passedWord x H hs ν u) =
        if ν = visitVacuumWord then StationaryFirstZeroTrace.passedWord x H hs ν u else 0
      exact P_passedWord x H hs ν u
  | some a =>
      simp only [partnerPassedWord, partnerRecordColumn, reduceCtorEq, and_false, ite_false]
      rw [partnerAppend_combination]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
      apply Finset.sum_eq_zero
      intro p hp
      have hp' := partnerCoefficients_support P a hp
      have hsupp := partner_address_positive P ν hp'
      rw [PartnerWalk.slotWord, dite_eq_left hsupp]
      have hn : (⟨ν.val + p, hsupp⟩ : VisitSlotWord) ≠ visitVacuumWord := by
        intro he
        have hz : PartnerWalk.disjointLines P PartnerWalk.vacuumWord.val := by
          simp [PartnerWalk.vacuumWord, PartnerWalk.disjointLines]
        exact combined_word_ne_ordinary P ν PartnerWalk.vacuumWord hz hp' (congrArg Subtype.val he)
      change _ • slotProjection x H d (· ≠ 1)
        (StationaryFirstZeroTrace.passedWord x H hs ⟨ν.val + p,hsupp⟩ u) = 0
      have hz := (P_passedWord (d := d) x H hs ⟨ν.val + p,hsupp⟩ u).trans (ite_eq_right hn)
      exact (congrArg (fun w : x.H.E => (partnerCoefficients P a) p • w) hz).trans (smul_zero _)

/-- The passed field has a vacuum-slot representative at the next
contact, with exactly the same physical record and past support. -/
def partnerNextRemainder (a : Option D.Index) (ν : PartnerWalk.Occupation)
    (u : (Slot (x := x) (H := H) hs decay).rem.E)
    (hu : (Slot hs decay).V PartnerWalk.vacuumWord u ∈ visitSlotSpace x H d (1 ≤ ·)) :
    {v : (Slot (x := x) (H := H) hs decay).rem.E //
      (Slot hs decay).V PartnerWalk.vacuumWord v = partnerPassedWord P hs decay a ν u} := by
  have hp := partnerPassedWord_past P hs decay a ν u hu
  have hv : partnerPassedWord P hs decay a ν u ∈ visitSlotSpace x H d (· ≠ 0) :=
    visitSlotSpace_mono x H d (fun n hn => by omega) hp
  change partnerPassedWord P hs decay a ν u ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) at hv
  rw [← visitSlotSpace_vacuum x H d hs] at hv
  exact ⟨Classical.choose hv, Classical.choose_spec hv⟩

/-- Reopening the vacuum slot preserves the mixed record Gram. -/
theorem partnerNextRemainder_inner (a b : Option D.Index) (ν η : PartnerWalk.Occupation)
    (hν : PartnerWalk.disjointLines P ν.val) (hη : PartnerWalk.disjointLines P η.val)
    (u v : (Slot (x := x) (H := H) hs decay).rem.E)
    (hu : (Slot hs decay).V PartnerWalk.vacuumWord u ∈ visitSlotSpace x H d (1 ≤ ·))
    (hv : (Slot hs decay).V PartnerWalk.vacuumWord v ∈ visitSlotSpace x H d (1 ≤ ·)) :
    ⟪(partnerNextRemainder P hs decay a ν u hu).val,
      (partnerNextRemainder P hs decay b η v hv).val⟫_ℂ =
      if ν = η ∧ a = b then ⟪u,v⟫_ℂ else 0 := by
  rw [← ((Slot hs decay).V PartnerWalk.vacuumWord).inner_map_map,
    (partnerNextRemainder P hs decay a ν u hu).property,
    (partnerNextRemainder P hs decay b η v hv).property]
  unfold partnerPassedWord
  rw [(visitFree d x).inner_map_map]
  obtain ⟨u₀, hu₀⟩ := physicalWalk_vacuum_slot (x := x) (H := H) hs decay
  exact partnerRecordColumn_inner P (stationaryWalk hs decay) u₀ hu₀ a b ν η hν hη u v

end PhysicalWalk

end QG.Scalar.Microscopic
