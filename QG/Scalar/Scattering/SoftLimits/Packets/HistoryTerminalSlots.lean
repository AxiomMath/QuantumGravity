import QG.Scalar.Scattering.Products.OrderedDegreeHistory
import QG.Scalar.Scattering.SoftLimits.Packets.SharedLeg

/-! Active slots and terminal points of the actual spectator lines. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {v : ℕ} {N : Fin (v+1) → ℕ}
    {d : Fin v → ℕ} {p : ∀ t, Shell (N t)}
    (step : ∀ t : Fin v, DegreeShellStep c (d t) (p t.castSucc) (p t.succ))

private theorem castAdd_ne_natAdd {a n : ℕ} (i : Fin a) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd a j := by
  intro he
  have h : i.val = a + j.val := congrArg Fin.val he
  omega

local notation "L" => historySpectatorLinks step

private theorem activeInput_terminal (t : Fin v) (i : Fin (step t).incoming) :
    (L).after ⟨t.castSucc, (step t).input (Fin.castAdd (step t).spectators i)⟩ = none := by
  cases he : (L).after ⟨t.castSucc, (step t).input (Fin.castAdd (step t).spectators i)⟩ with
  | none => rfl
  | some y =>
    obtain ⟨w, j, hw, _⟩ := (historySpectatorLinks_after step _ y).mp he
    have htw : t = w := Fin.castSucc_injective _ (congrArg Sigma.fst hw)
    subst w
    injection hw with _ h
    exact (castAdd_ne_natAdd i j ((step t).input.injective h)).elim

private theorem activeOutput_terminal (t : Fin v) (i : Fin (step t).outgoing) :
    (L).before ⟨t.succ, (step t).output (Fin.castAdd (step t).spectators i)⟩ = none := by
  cases he : (L).before ⟨t.succ, (step t).output (Fin.castAdd (step t).spectators i)⟩ with
  | none => rfl
  | some y =>
    obtain ⟨w, j, _, hw⟩ := (historySpectatorLinks_after step y _).mp (((L).inverse _ _).mpr he)
    have htw : t = w := Fin.succ_injective _ (congrArg Sigma.fst hw)
    subst w
    injection hw with _ h
    exact (castAdd_ne_natAdd i j ((step t).output.injective h)).elim

/-- At an interior incoming boundary, precisely the active inputs end lines. -/
def historyInputEndpoints (t : Fin v) :
    Fin (step t).incoming ≃ {x : HistorySlot N // (L).after x = none ∧ x.1 = t.castSucc} := by
  refine Equiv.ofBijective (fun i => ⟨⟨t.castSucc, (step t).input (Fin.castAdd _ i)⟩,
    activeInput_terminal step t i, rfl⟩) ⟨?_, ?_⟩
  · intro i j hij
    have he := congrArg Subtype.val hij
    injection he with _ he'
    exact Fin.castAdd_injective _ _ ((step t).input.injective he')
  · rintro ⟨⟨w, j⟩, hj, hw⟩
    change w = t.castSucc at hw
    subst w
    have hcases (k : Fin ((step t).incoming + (step t).spectators)) :
        (L).after ⟨t.castSucc, (step t).input k⟩ = none → ∃ i, Fin.castAdd _ i = k := by
      refine Fin.addCases (fun i _ => ⟨i, rfl⟩) (fun i hk => ?_) k
      have he : (L).after ⟨t.castSucc, (step t).input (Fin.natAdd _ i)⟩ =
          some ⟨t.succ, (step t).output (Fin.natAdd _ i)⟩ :=
        (historySpectatorLinks_after step _ _).mpr ⟨t, i, rfl, rfl⟩
      rw [he] at hk
      contradiction
    obtain ⟨i, hi⟩ := hcases ((step t).input.symm j) (by simpa using hj)
    exact ⟨i, Subtype.ext (by simp [hi])⟩

/-- At an interior outgoing boundary, precisely the active outputs start lines. -/
def historyOutputEndpoints (t : Fin v) :
    Fin (step t).outgoing ≃ {x : HistorySlot N // (L).before x = none ∧ x.1 = t.succ} := by
  refine Equiv.ofBijective (fun i => ⟨⟨t.succ, (step t).output (Fin.castAdd _ i)⟩,
    activeOutput_terminal step t i, rfl⟩) ⟨?_, ?_⟩
  · intro i j hij
    have he := congrArg Subtype.val hij
    injection he with _ he'
    exact Fin.castAdd_injective _ _ ((step t).output.injective he')
  · rintro ⟨⟨w, j⟩, hj, hw⟩
    change w = t.succ at hw
    subst w
    have hcases (k : Fin ((step t).outgoing + (step t).spectators)) :
        (L).before ⟨t.succ, (step t).output k⟩ = none → ∃ i, Fin.castAdd _ i = k := by
      refine Fin.addCases (fun i _ => ⟨i, rfl⟩) (fun i hk => ?_) k
      have he : (L).before ⟨t.succ, (step t).output (Fin.natAdd _ i)⟩ =
          some ⟨t.castSucc, (step t).input (Fin.natAdd _ i)⟩ :=
        ((L).inverse _ _).mp ((historySpectatorLinks_after step _ _).mpr ⟨t, i, rfl, rfl⟩)
      rw [he] at hk
      contradiction
    obtain ⟨i, hi⟩ := hcases ((step t).output.symm j) (by simpa using hj)
    exact ⟨i, Subtype.ext (by simp [hi])⟩

@[simp] theorem historyInputEndpoints_slot (t : Fin v) (i : Fin (step t).incoming) :
    (historyInputEndpoints step t i).val =
      ⟨t.castSucc, (step t).input (Fin.castAdd _ i)⟩ := rfl

@[simp] theorem historyOutputEndpoints_slot (t : Fin v) (i : Fin (step t).outgoing) :
    (historyOutputEndpoints step t i).val =
      ⟨t.succ, (step t).output (Fin.castAdd _ i)⟩ := rfl

/-- The full Cartesian layer total is conserved, including the unchanged spectators. -/
theorem degreeShellStep_total {a b e : ℕ} {q : Shell a} {r : Shell b}
    (h : DegreeShellStep c e q r) :
    total (c.hbar • q) = total (c.hbar • r) := by
  change (∑ i, nullVec (c.hbar • q i)) = ∑ i, nullVec (c.hbar • r i)
  rw [← h.input.sum_comp (fun i => nullVec (c.hbar • q i)),
    ← h.output.sum_comp (fun i => nullVec (c.hbar • r i))]
  simp only [Fin.sum_univ_add]
  have hconserve := h.conserve
  unfold total at hconserve
  rw [hconserve]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg (fun k => nullVec (c.hbar • k)) (h.keeps i)

include step in
/-- The common total persists through every layer of the history. -/
theorem degreeHistory_total (t : Fin (v+1)) :
    total (c.hbar • p 0) = total (c.hbar • p t) :=
  Fin.induction rfl (fun k hk => hk.trans (degreeShellStep_total (step k))) t

private theorem before_initial_none (i : Fin (N 0)) :
    (L).before ⟨0, i⟩ = none := by
  cases he : (L).before ⟨0, i⟩ with
  | none => rfl
  | some y =>
    have h := (L).strictly_ordered y ⟨0, i⟩ (((L).inverse _ _).mpr he)
    change y.1.val < 0 at h
    omega

private theorem after_final_none (i : Fin (N (Fin.last v))) :
    (L).after ⟨Fin.last v, i⟩ = none := by
  cases he : (L).after ⟨Fin.last v, i⟩ with
  | none => rfl
  | some y =>
    have h := (L).strictly_ordered ⟨Fin.last v, i⟩ y he
    change v < y.1.val at h
    have hy := y.1.isLt
    omega

/-- Every initial slot starts a line. -/
def historyInitialEndpoints :
    Fin (N 0) ≃ {x : HistorySlot N // (L).before x = none ∧ x.1 = 0} := by
  refine Equiv.ofBijective (fun i => ⟨⟨0, i⟩, before_initial_none step i, rfl⟩) ⟨?_, ?_⟩
  · intro i j hij
    simpa using congrArg Subtype.val hij
  · rintro ⟨⟨t, i⟩, _, ht⟩
    change t = 0 at ht
    subst t
    exact ⟨i, rfl⟩

/-- Every final slot ends a line. -/
def historyFinalEndpoints :
    Fin (N (Fin.last v)) ≃
      {x : HistorySlot N // (L).after x = none ∧ x.1 = Fin.last v} := by
  refine Equiv.ofBijective (fun i => ⟨⟨Fin.last v, i⟩, after_final_none step i, rfl⟩) ⟨?_, ?_⟩
  · intro i j hij
    simpa using congrArg Subtype.val hij
  · rintro ⟨⟨t, i⟩, _, ht⟩
    change t = Fin.last v at ht
    subst t
    exact ⟨i, rfl⟩

@[simp] theorem historyInitialEndpoints_slot (i : Fin (N 0)) :
    (historyInitialEndpoints step i).val = ⟨0, i⟩ := rfl

@[simp] theorem historyFinalEndpoints_slot (i : Fin (N (Fin.last v))) :
    (historyFinalEndpoints step i).val = ⟨Fin.last v, i⟩ := rfl

/-- No line can run from the initial layer through to the final layer on hard supports. -/
theorem hard_history_no_through_line {t w : Fin (v+1)}
    {P : Set (Shell (N t))} {Q : Set (Shell (N w))}
    (h : Hard P Q) (ht : 2 ≤ N t) (hw : 2 ≤ N w)
    (hp : c.hbar • p t ∈ P) (hq : c.hbar • p w ∈ Q)
    (hconserve : total (c.hbar • p t) = total (c.hbar • p w))
    (i : Fin (N t)) (j : Fin (N w)) :
    (L).finish ⟨t, i⟩ ≠ ⟨w, j⟩ := by
  intro he
  have hkeep := (L).datum_finish_eq (fun x => p x.1 x.2)
    (historySpectatorLinks_keeps step) ⟨t, i⟩
  rw [he] at hkeep
  exact hard_no_shared_leg ht hw h hp hq hconserve i j (congrArg (c.hbar • ·) hkeep.symm)

end QG.Scalar.Scattering
