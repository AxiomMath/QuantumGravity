import QG.Canonical.NativeNetwork
import QG.Witness.Dilation

/-! The finite normal event kernel on the exact stored pilot histories. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Recognition QG.Witness
open QG.ScalarModel.Stations (Record prefixRecord)

private def eventOperator {H : Hilbert} {n : ℕ} (A : Fin n → Op H)
    (mass : ∀ v, ∑ m, ‖A m v‖ ^ 2 = ‖v‖ ^ 2) (D : Set ℕ) : Operation H H := by
  let V (m : Fin n) := if m.val ∈ D then A m else 0
  have hsum (v : H.E) : Summable (fun m => ‖V m v‖ ^ 2) := (hasSum_fintype _).summable
  have hb (v : H.E) : (∑' m, ‖V m v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
    rw [tsum_fintype, ← mass v]
    exact Finset.sum_le_sum fun m _ => by
      by_cases hm : m.val ∈ D <;> simp [V, hm]
  exact dilation (stack V hsum hb) (stackBound V hsum hb)

private theorem eventOperator_pull {H : Hilbert} {n : ℕ} (A : Fin n → Op H)
    (mass : ∀ v, ∑ m, ‖A m v‖ ^ 2 = ‖v‖ ^ 2) (D : Set ℕ) (B : Op H) :
    (eventOperator A mass D).pull B = ∑ m : Fin n, if m.val ∈ D then oneKraus (A m) B else 0 := by
  apply operatorDiag
  intro v
  rw [eventOperator, show (dilation _ _).pull B = dilatedPull _ B from rfl,
    ← (dilatedPair _ B v v).tsum_eq, tsum_fintype, sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro m _
  change ⟪(if m.val ∈ D then A m else 0) v, B ((if m.val ∈ D then A m else 0) v)⟫_ℂ = _
  by_cases hm : m.val ∈ D
  · simp only [hm, ite_true]
    exact (sandwichEntry (A m) B v v).symm
  · simp [hm]

private theorem read_eventOperator {H : Hilbert} {n : ℕ} (A : Fin n → Op H)
    (mass : ∀ v, ∑ m, ‖A m v‖ ^ 2 = ‖v‖ ^ 2) (D : Set ℕ) (ρ : State H) (B : Op H) :
    ρ.read ((eventOperator A mass D).pull B) =
      ∑ m : Fin n, if m.val ∈ D then ρ.read (oneKraus (A m) B) else 0 := by
  rw [eventOperator_pull]
  change (readFunctional ρ) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  split <;> simp [readFunctional, Density.read]

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : QG.Canonical.Background x} {Harm : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b Harm} {N : ℕ} {L C : ℝ}

variable (T : PilotPlan w P N L C) (i : Fin 6)

private theorem history_injective :
    Function.Injective (fun r : NativePilot.Prefix T i => PilotAdmission.history i r.val) := by
  intro r q h
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp r.property
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp q.property
  apply Subtype.ext
  funext j
  by_cases hj : j < i
  · have he := congrArg (fun p : PilotAdmission.RequestHistory => p.2 j.val) h
    simp only [PilotAdmission.history, Fin.lt_def.mp hj, dite_true, Fin.eta] at he
    exact_mod_cast he
  · rw [← hs, ← ht]
    simp [prefixRecord, hj]

private def historyAt (h : PilotAdmission.RequestHistory) : Option (NativePilot.Prefix T i) :=
  if p : ∃ r : NativePilot.Prefix T i, PilotAdmission.history i r.val = h then
    some (Classical.choose p)
  else none

private theorem historyAt_history (r : NativePilot.Prefix T i) :
    historyAt T i (PilotAdmission.history i r.val) = some r := by
  have h : ∃ q : NativePilot.Prefix T i, PilotAdmission.history i q.val = PilotAdmission.history i r.val :=
    ⟨r, rfl⟩
  rw [historyAt, dite_eq_left h]
  exact congrArg some (history_injective T i (Classical.choose_spec h))

private theorem historyAt_some (r : NativePilot.Prefix T i) (h : PilotAdmission.RequestHistory) :
    historyAt T i h = some r ↔ h = PilotAdmission.history i r.val := by
  constructor
  · intro hh
    unfold historyAt at hh
    split at hh
    · rename_i he
      have hs := (Classical.choose_spec he).symm
      rwa [Option.some.inj hh] at hs
    · cases hh
  · rintro rfl
    exact historyAt_history T i r

local instance : MeasurableSpace (Option (NativePilot.Prefix T i)) := ⊤

private theorem historyAt_measurable : Measurable (historyAt T i) := by
  apply measurable_to_countable'
  intro r
  cases r with
  | some r =>
    have he : historyAt T i ⁻¹' {some r} = {PilotAdmission.history i r.val} := by
      ext h
      exact historyAt_some T i r h
    rw [he]
    exact measurableSet_singleton _
  | none =>
    have he : historyAt T i ⁻¹' {none} =
        (Set.range (fun r : NativePilot.Prefix T i => PilotAdmission.history i r.val))ᶜ := by
      ext h
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_range]
      unfold historyAt
      split <;> simp_all
    rw [he]
    exact (Set.finite_range _).measurableSet.compl

private def outcomeCount (r : Option (NativePilot.Prefix T i)) : ℕ :=
  match r with
  | none => 1
  | some r => PilotAdmission.resultCount T i r.val

private def historyOp (A : NativePilot.Prefix T i → ℕ → Op x.H) :
    (r : Option (NativePilot.Prefix T i)) → Fin (outcomeCount T i r) → Op x.H
  | none, _ => 1
  | some r, m => A r m.val

variable (A : NativePilot.Prefix T i → ℕ → Op x.H)
variable (mass : ∀ r v, ∑ m ∈ Finset.range (PilotAdmission.resultCount T i r.val),
  ‖A r m v‖ ^ 2 = ‖v‖ ^ 2)

include mass in
private theorem history_mass (r : Option (NativePilot.Prefix T i)) (v : x.H.E) :
    ∑ m, ‖historyOp T i A r m v‖ ^ 2 = ‖v‖ ^ 2 := by
  cases r with
  | none =>
    change ∑ _ : Fin 1, ‖v‖ ^ 2 = _
    exact Fin.sum_univ_one _
  | some r =>
    exact (Fin.sum_univ_eq_sum_range (fun m => ‖A r m v‖ ^ 2) _).trans (mass r v)

/-- Each padded stored history selects its fixed complete row. Histories
outside the installed record set have the identity at outcome zero. -/
def stageInstrument : PilotAdmission.StageInstrument x where
  event h D := eventOperator (historyOp T i A (historyAt T i h))
    (history_mass T i A mass (historyAt T i h)) D
  total h := by
    rw [eventOperator_pull]
    apply operatorDiag
    intro v
    simp only [Set.mem_univ, ite_true, sum_apply, inner_sum, oneKraus,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K]
    exact_mod_cast (history_mass T i A mass (historyAt T i h) v)
  countable h D _ disj ρ B := by
    simp only [read_eventOperator]
    apply hasSum_sum
    intro m _
    by_cases hm : m.val ∈ ⋃ j, D j
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
      rw [ite_eq_left hm]
      let value := ρ.read (oneKraus (historyOp T i A (historyAt T i h) m) B)
      have hs : HasSum (fun l => if m.val ∈ D l then value else 0)
          (if m.val ∈ D j then value else 0) := hasSum_single j fun l hl =>
        ite_eq_right (fun he => Set.disjoint_left.mp (disj hl) he hj)
      simpa only [ite_eq_left hj] using hs
    · have hnone (j : ℕ) : m.val ∉ D j := fun hj => hm (Set.mem_iUnion.mpr ⟨j, hj⟩)
      simp only [hm, ite_false, hnone, hasSum_zero]
  settings D _ ρ B := by
    have hm : Measurable (fun r : Option (NativePilot.Prefix T i) =>
        ρ.read ((eventOperator (historyOp T i A r) (history_mass T i A mass r) D).pull B)) :=
      fun _ _ => MeasurableSpace.measurableSet_top
    exact hm.comp (historyAt_measurable T i)

theorem stageInstrument_pull (r : NativePilot.Prefix T i) (D : Set ℕ) (B : Op x.H) :
    ((stageInstrument T i A mass).event (PilotAdmission.history i r.val) D).pull B =
      ∑ m ∈ Finset.range (PilotAdmission.resultCount T i r.val),
        if m ∈ D then oneKraus (A r m) B else 0 := by
  change (fun o => (eventOperator (historyOp T i A o) (history_mass T i A mass o) D).pull B)
    (historyAt T i (PilotAdmission.history i r.val)) = _
  rw [historyAt_history]
  change (eventOperator (historyOp T i A (some r)) (history_mass T i A mass (some r)) D).pull B = _
  rw [eventOperator_pull]
  exact Fin.sum_univ_eq_sum_range (fun m => if m ∈ D then oneKraus (A r m) B else 0) _

end QG.Scalar.Laboratory.NativePilotAdmission
