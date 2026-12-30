import QG.Scalar.Scattering.SoftLimits.Packets.HistoryTerminalSlots
import QG.Scalar.Scattering.SoftLimits.Packets.HardEndpointPower

/-! Identify the conserving cut diagram of a finite shell history. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {v : ℕ} {N : Fin (v+1) → ℕ}
    {d : Fin v → ℕ} {p : ∀ t, Shell (N t)}
    (step : ∀ t : Fin v, DegreeShellStep c (d t) (p t.castSucc) (p t.succ))

local notation "L" => historySpectatorLinks step

private abbrev Start := {x : HistorySlot N // (L).before x = none}
private abbrev Finish := {x : HistorySlot N // (L).after x = none}

private def Internal := {x : Start step // x.val.1 ≠ 0 ∧ ((L).finish x.val).1 ≠ Fin.last v}
private def Incoming := {x : Start step // ((L).finish x.val).1 ≠ Fin.last v}
private def Outgoing := {x : Finish step // ((L).start x.val).1 ≠ 0}

private local instance : Fintype (Internal step) := inferInstanceAs
  (Fintype {x : Start step // x.val.1 ≠ 0 ∧ ((L).finish x.val).1 ≠ Fin.last v})

private def incomingTime (x : Incoming step) : Fin v :=
  ⟨((L).finish x.val.val).1.val, by
    by_contra hh
    exact x.property (Fin.eq_last_of_not_lt hh)⟩

private def outgoingTime (x : Outgoing step) : Fin v :=
  ((L).start x.val.val).1.pred x.property

private def internalIn (x : Internal step) : Incoming step := ⟨x.val, x.property.2⟩

private def internalOut (x : Internal step) : Outgoing step :=
  ⟨(L).endpoints x.val, by
    change ((L).start ((L).finish x.val.val)).1 ≠ 0
    rw [(L).start_of_finish, (L).start_unchanged_of_no_before x.val.property]
    exact x.property.1⟩

private def internalMomentum (x : Internal step) : Four :=
  nullVec (c.hbar • p x.val.val.1 x.val.val.2)

private theorem internalOrder (x : Internal step) :
    outgoingTime step (internalOut step x) < incomingTime step (internalIn step x) := by
  have hx := (L).time_le_finish x.val.val
  change x.val.val.1.val ≤ ((L).finish x.val.val).1.val at hx
  change (((L).start ((L).finish x.val.val)).1.pred _).val < ((L).finish x.val.val).1.val
  have hp := congrArg (fun t : Fin (v+1) => t.val)
    (Fin.succ_pred ((L).start ((L).finish x.val.val)).1 (internalOut step x).property)
  change (((L).start ((L).finish x.val.val)).1.pred (internalOut step x).property).val + 1 =
    ((L).start ((L).finish x.val.val)).1.val at hp
  have he : ((L).start ((L).finish x.val.val)).1.val = x.val.val.1.val := by
    rw [(L).start_of_finish, (L).start_unchanged_of_no_before x.val.property]
  omega

private abbrev NoThrough :=
  ∀ i : Fin (N 0), ∀ j : Fin (N (Fin.last v)),
    (L).finish ⟨0, i⟩ ≠ ⟨Fin.last v, j⟩

private def externalIn (h : NoThrough step) (i : Fin (N 0)) : Incoming step :=
  ⟨⟨(historyInitialEndpoints step i).val, (historyInitialEndpoints step i).property.1⟩, by
    rw [historyInitialEndpoints_slot]
    intro he
    have hh : ∃ j : Fin (N (Fin.last v)), (L).finish ⟨0, i⟩ = ⟨Fin.last v, j⟩ := by
      generalize (L).finish ⟨0, i⟩ = x at he ⊢
      rcases x with ⟨t, j⟩
      change t = Fin.last v at he
      subst t
      exact ⟨j, rfl⟩
    exact hh.elim (h i)⟩

private def externalOut (h : NoThrough step) (j : Fin (N (Fin.last v))) : Outgoing step :=
  ⟨⟨(historyFinalEndpoints step j).val, (historyFinalEndpoints step j).property.1⟩, by
    rw [historyFinalEndpoints_slot]
    intro he
    have hh : ∃ i : Fin (N 0), (L).start ⟨Fin.last v, j⟩ = ⟨0, i⟩ := by
      generalize (L).start ⟨Fin.last v, j⟩ = x at he ⊢
      rcases x with ⟨t, i⟩
      change t = 0 at he
      subst t
      exact ⟨i, rfl⟩
    obtain ⟨i, hi⟩ := hh
    exact h i j (hi ▸ ((L).finish_of_start ⟨Fin.last v, j⟩).trans
      ((L).finish_unchanged_of_no_after (historyFinalEndpoints step j).property.1))⟩

private def allIncoming (h : NoThrough step) : Fin (N 0) ⊕ Internal step ≃ Incoming step := by
  refine Equiv.ofBijective (Sum.elim (externalIn step h) (internalIn step)) ⟨?_, ?_⟩
  · intro x y he
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have he' := congrArg (fun k : Incoming step => k.val.val) he
        change (⟨0, i⟩ : HistorySlot N) = ⟨0, j⟩ at he'
        simpa using he'
      | inr e =>
        have he' := congrArg (fun k : Incoming step => k.val.val.1) he
        exact (e.property.1 he'.symm).elim
    | inr e =>
      cases y with
      | inl i =>
        have he' := congrArg (fun k : Incoming step => k.val.val.1) he
        exact (e.property.1 he').elim
      | inr f =>
        exact congrArg Sum.inr (Subtype.ext (congrArg (fun k : Incoming step => k.val) he))
  · rintro ⟨⟨⟨t, i⟩, hstart⟩, hfinish⟩
    by_cases ht : t = 0
    · subst t
      exact ⟨.inl i, rfl⟩
    · exact ⟨.inr ⟨⟨⟨t, i⟩, hstart⟩, ht, hfinish⟩, rfl⟩

private def allOutgoing (h : NoThrough step) :
    Fin (N (Fin.last v)) ⊕ Internal step ≃ Outgoing step := by
  refine Equiv.ofBijective (Sum.elim (externalOut step h) (internalOut step)) ⟨?_, ?_⟩
  · intro x y he
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have he' := congrArg (fun k : Outgoing step => k.val.val) he
        change (⟨Fin.last v, i⟩ : HistorySlot N) = ⟨Fin.last v, j⟩ at he'
        simpa using he'
      | inr e =>
        have he' := congrArg (fun k : Outgoing step => k.val.val.1) he
        exact (e.property.2 he'.symm).elim
    | inr e =>
      cases y with
      | inl i =>
        have he' := congrArg (fun k : Outgoing step => k.val.val.1) he
        exact (e.property.2 he').elim
      | inr f =>
        exact congrArg Sum.inr (Subtype.ext ((L).endpoints.injective (congrArg Subtype.val he)))
  · rintro ⟨⟨⟨t, i⟩, hfinish⟩, hstart⟩
    by_cases ht : t = Fin.last v
    · subst t
      exact ⟨.inl i, rfl⟩
    · let y : Finish step := ⟨⟨t, i⟩, hfinish⟩
      let x : Start step := (L).endpoints.symm y
      have hx : (L).endpoints x = y := (L).endpoints.apply_symm_apply y
      refine ⟨.inr ⟨x, hstart, ?_⟩, Subtype.ext hx⟩
      change ((L).endpoints x).val.1 ≠ Fin.last v
      rw [hx]
      exact ht

private def incomingAt (t : Fin v) :
    {x : Incoming step // incomingTime step x = t} ≃
      {x : HistorySlot N // (L).after x = none ∧ x.1 = t.castSucc} := by
  refine Equiv.ofBijective (fun x => ⟨(L).finish x.val.val.val,
    (L).finish_terminal _, Fin.ext (congrArg (fun a : Fin v => a.val) x.property)⟩) ⟨?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    apply Subtype.ext
    apply (L).endpoints.injective
    exact Subtype.ext (congrArg
      (fun z : {x : HistorySlot N // (L).after x = none ∧ x.1 = t.castSucc} => z.val) he)
  · rintro ⟨y, hterminal, ht⟩
    let x := (L).endpoints.symm ⟨y, hterminal⟩
    have hf : (L).finish x.val = y := congrArg Subtype.val ((L).endpoints.apply_symm_apply _)
    have hne : ((L).finish x.val).1 ≠ Fin.last v := by
      rw [hf, ht]
      intro he
      have hn : t.val = v := congrArg Fin.val he
      omega
    refine ⟨⟨⟨x, hne⟩, Fin.ext ?_⟩, Subtype.ext hf⟩
    change ((L).finish x.val).1.val = t.val
    rw [hf, ht]
    rfl

private def outgoingAt (t : Fin v) :
    {x : Outgoing step // outgoingTime step x = t} ≃
      {x : HistorySlot N // (L).before x = none ∧ x.1 = t.succ} := by
  refine Equiv.ofBijective (fun x => ⟨(L).start x.val.val.val,
    (L).start_terminal _, ?_⟩) ⟨?_, ?_⟩
  · have he := congrArg Fin.succ x.property
    simpa only [outgoingTime, Fin.succ_pred] using he
  · intro x y he
    apply Subtype.ext
    apply Subtype.ext
    apply (L).endpoints.symm.injective
    exact Subtype.ext (congrArg
      (fun z : {x : HistorySlot N // (L).before x = none ∧ x.1 = t.succ} => z.val) he)
  · rintro ⟨x, hterminal, ht⟩
    let y := (L).endpoints ⟨x, hterminal⟩
    have hf : (L).start y.val = x := congrArg Subtype.val ((L).endpoints.symm_apply_apply _)
    have hne : ((L).start y.val).1 ≠ 0 := by
      rw [hf, ht]
      exact Fin.succ_ne_zero t
    refine ⟨⟨⟨y, hne⟩, Fin.succ_injective _ ?_⟩, Subtype.ext hf⟩
    change (((L).start y.val).1.pred hne).succ = t.succ
    rw [Fin.succ_pred, hf, ht]

private def inSlots (h : NoThrough step) (t : Fin v) :=
  (historyInputEndpoints step t).trans ((incomingAt step t).symm.trans
    ((Equiv.subtypeEquiv (allIncoming step h)
      (p := fun x => Sum.elim (incomingTime step ∘ externalIn step h)
        (incomingTime step ∘ internalIn step) x = t)
      (q := fun x => incomingTime step x = t)
      (fun x => by cases x <;> rfl)).symm))

private def outSlots (h : NoThrough step) (t : Fin v) :=
  (historyOutputEndpoints step t).trans ((outgoingAt step t).symm.trans
    ((Equiv.subtypeEquiv (allOutgoing step h)
      (p := fun x => Sum.elim (outgoingTime step ∘ externalOut step h)
        (outgoingTime step ∘ internalOut step) x = t)
      (q := fun x => outgoingTime step x = t)
      (fun x => by cases x <;> rfl)).symm))

include step in
/-- Every actual conserving history with two or more vertices on the hard
supports has total exact vertex exponent at least the external degree. -/
theorem hard_degreeHistory_power {P : Set (Shell (N 0))} {Q : Set (Shell (N (Fin.last v)))}
    (h : Hard P Q) (hp : c.hbar • p 0 ∈ P) (hq : c.hbar • p (Fin.last v) ∈ Q)
    (hr : 2 ≤ N 0) (hs : 2 ≤ N (Fin.last v)) (hv : 2 ≤ v) :
    (N 0 : ℤ) + N (Fin.last v) ≤ ∑ t, ((d t : ℤ) - 2) := by
  have htotal := degreeHistory_total step (Fin.last v)
  have hn := hard_history_no_through_line step h hr hs hp hq htotal
  have hsum : ∑ a, signedLegs (c.hbar • p 0) (c.hbar • p (Fin.last v)) a = 0 := by
    rw [signedLegs_sum_eq, htotal, sub_self]
  suffices hb : ∀ t,
      (∑ i : Fin (step t).incoming,
        Sum.elim (fun i => nullVec (c.hbar • p 0 i)) (internalMomentum step)
          (inSlots step hn t i).val) =
        ∑ i : Fin (step t).outgoing,
          Sum.elim (fun i => nullVec (c.hbar • p (Fin.last v) i)) (internalMomentum step)
            (outSlots step hn t i).val by
    have he := hard_ordered_endpoint_power h hp hq hsum
      (incomingTime step ∘ externalIn step hn) (outgoingTime step ∘ externalOut step hn)
      (outgoingTime step ∘ internalOut step) (incomingTime step ∘ internalIn step)
      (internalMomentum step) (internalOrder step)
      (fun i => by simp [internalMomentum, minkowski, nullVec, pow_two])
      (fun t => (step t).incoming_ge) (fun t => (step t).outgoing_ge)
      (inSlots step hn) (outSlots step hn) hb hv
    refine he.trans_eq (Finset.sum_congr rfl fun t _ => ?_)
    have hd : ((step t).incoming : ℤ) + (step t).outgoing = d t := by
      exact_mod_cast (step t).degree
    rw [hd]
  intro t
  have hcons := (step t).conserve
  unfold total at hcons
  refine (Finset.sum_congr rfl ?_).trans (hcons.trans (Finset.sum_congr rfl ?_).symm)
  · intro i _
    have he := congrArg Subtype.val ((incomingAt step t).apply_symm_apply (historyInputEndpoints step t i))
    rw [historyInputEndpoints_slot] at he
    generalize hz : (inSlots step hn t i).val = x
    have hx := congrArg (fun z => z.val) ((Equiv.subtypeEquiv (allIncoming step hn)
      (p := fun x => Sum.elim (incomingTime step ∘ externalIn step hn)
        (incomingTime step ∘ internalIn step) x = t)
      (q := fun x => incomingTime step x = t)
      (fun x => by cases x <;> rfl)).apply_symm_apply
      ((incomingAt step t).symm (historyInputEndpoints step t i)))
    change allIncoming step hn (inSlots step hn t i).val = _ at hx
    rw [hz] at hx
    change (L).finish ((incomingAt step t).symm (historyInputEndpoints step t i)).val.val.val =
      _ at he
    rw [← hx] at he
    have hkeep := (L).datum_finish_eq (fun x => p x.1 x.2)
      (historySpectatorLinks_keeps step) (allIncoming step hn x).val.val
    rw [show (L).finish (allIncoming step hn x).val.val =
      ⟨t.castSucc, (step t).input (Fin.castAdd _ i)⟩ from he] at hkeep
    cases x <;> exact congrArg (fun k => nullVec (c.hbar • k)) hkeep.symm
  · intro i _
    have he := congrArg Subtype.val ((outgoingAt step t).apply_symm_apply (historyOutputEndpoints step t i))
    rw [historyOutputEndpoints_slot] at he
    generalize hz : (outSlots step hn t i).val = x
    have hx := congrArg (fun z => z.val) ((Equiv.subtypeEquiv (allOutgoing step hn)
      (p := fun x => Sum.elim (outgoingTime step ∘ externalOut step hn)
        (outgoingTime step ∘ internalOut step) x = t)
      (q := fun x => outgoingTime step x = t)
      (fun x => by cases x <;> rfl)).apply_symm_apply
      ((outgoingAt step t).symm (historyOutputEndpoints step t i)))
    change allOutgoing step hn (outSlots step hn t i).val = _ at hx
    rw [hz] at hx
    change (L).start ((outgoingAt step t).symm (historyOutputEndpoints step t i)).val.val.val =
      _ at he
    rw [← hx] at he
    have hkeep := (L).datum_start_eq (fun x => p x.1 x.2)
      (historySpectatorLinks_keeps step) (allOutgoing step hn x).val.val
    rw [show (L).start (allOutgoing step hn x).val.val =
      ⟨t.succ, (step t).output (Fin.castAdd _ i)⟩ from he] at hkeep
    cases x with
    | inl j => exact congrArg (fun k => nullVec (c.hbar • k)) hkeep.symm
    | inr j =>
      change p t.succ ((step t).output (Fin.castAdd _ i)) =
        p ((L).finish j.val.val).1 ((L).finish j.val.val).2 at hkeep
      have hm := (L).datum_finish_eq (fun x => p x.1 x.2)
        (historySpectatorLinks_keeps step) j.val.val
      exact congrArg (fun k => nullVec (c.hbar • k)) ((hkeep.trans hm).symm)

end QG.Scalar.Scattering
