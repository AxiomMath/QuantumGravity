import QG.Scalar.Integration.Operations.Admission

/-! Ordered countable menus of deterministic requests on the reached stock. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration

open ScalarModel Witness Canonical.Admission

variable {c : Constants} {x : Realized c}

/-- The command and background are fixed for each menu evaluation. Each row
supplies its refusal test and both defaulted quotations on the actual ensemble. -/
structure ObservableMenu (x : Realized c) where
  row : ℕ → Decision x
  row_inputs : ∀ n k b ρ u r, row n k b ρ u = some r →
    r.background = b ∧ r.stock = ρ ∧ r.history = u
  row_presentation : ∀ n k b ρ σ u, SameState ρ σ →
    row n k b σ u = (row n k b ρ u).map (fun r => {r with stock := σ})
  row_observable : ∀ n, observable (row n)

namespace ObservableMenu

variable (M : ObservableMenu x)

/-- The least available row at the fixed input, or refusal when all rows refuse. -/
def selectedRow (k : Command) (b : Label) (ρ : State x.H) (u : Record) : Option ℕ :=
  if h : ∃ n, M.row n k b ρ u ≠ none then some (Nat.find h) else none

theorem selectedRow_some {k b ρ u n} :
    M.selectedRow k b ρ u = some n ↔
      M.row n k b ρ u ≠ none ∧ ∀ j < n, M.row j k b ρ u = none := by
  unfold selectedRow
  split
  · rename_i h
    simpa only [Option.some.injEq, not_ne_iff] using (Nat.find_eq_iff (m := n) h)
  · rename_i h
    constructor
    · simp
    · exact fun hn => (h ⟨n, hn.1⟩).elim

theorem selectedRow_none {k b ρ u} :
    M.selectedRow k b ρ u = none ↔ ∀ n, M.row n k b ρ u = none := by
  unfold selectedRow
  split
  · rename_i h
    constructor
    · simp
    · exact fun hn => (Nat.find_spec h (hn _)).elim
  · rename_i h
    simpa only [true_iff, not_exists, not_ne_iff] using h

/-- The winning row returns its whole request and both corresponding prices. -/
def answer : Decision x := fun k b ρ u =>
  (M.selectedRow k b ρ u).bind (fun n => M.row n k b ρ u)

theorem answer_none {k b ρ u} :
    M.answer k b ρ u = none ↔ ∀ n, M.row n k b ρ u = none := by
  unfold answer
  cases hi : M.selectedRow k b ρ u with
  | none => exact ⟨fun _ => M.selectedRow_none.mp hi, fun _ => rfl⟩
  | some n =>
    exact ⟨fun h => ((M.selectedRow_some.mp hi).1 h).elim,
      fun h => ((M.selectedRow_some.mp hi).1 (h n)).elim⟩

theorem answer_some {k b ρ u r} :
    M.answer k b ρ u = some r ↔ ∃ n,
      M.row n k b ρ u = some r ∧ ∀ j < n, M.row j k b ρ u = none := by
  constructor
  · intro h
    cases hi : M.selectedRow k b ρ u with
    | none => simp [answer, hi] at h
    | some n =>
      exact ⟨n, by simpa only [answer, hi, Option.bind_some] using h,
        (M.selectedRow_some.mp hi).2⟩
  · rintro ⟨n, hr, hprior⟩
    have hi := M.selectedRow_some.mpr ⟨by rw [hr]; exact Option.some_ne_none _, hprior⟩
    simpa only [answer, hi, Option.bind_some] using hr

theorem answer_inputs {k b ρ u r} (h : M.answer k b ρ u = some r) :
    r.background = b ∧ r.stock = ρ ∧ r.history = u := by
  obtain ⟨n, hr, _⟩ := M.answer_some.mp h
  exact M.row_inputs n k b ρ u r hr

theorem selectedRow_presentation {k b ρ σ u} (he : SameState ρ σ) :
    M.selectedRow k b σ u = M.selectedRow k b ρ u := by
  have hnone (n : ℕ) : M.row n k b σ u = none ↔ M.row n k b ρ u = none := by
    rw [M.row_presentation n k b ρ σ u he]
    exact Option.map_eq_none_iff
  cases hi : M.selectedRow k b ρ u with
  | none => exact M.selectedRow_none.mpr fun n => (hnone n).mpr (M.selectedRow_none.mp hi n)
  | some n =>
    obtain ⟨hn, hprior⟩ := M.selectedRow_some.mp hi
    exact M.selectedRow_some.mpr
      ⟨fun h => hn ((hnone n).mp h), fun j hj => (hnone j).mpr (hprior j hj)⟩

theorem answer_presentation {k b ρ σ u} (he : SameState ρ σ) :
    M.answer k b σ u = (M.answer k b ρ u).map (fun r => {r with stock := σ}) := by
  unfold answer
  rw [M.selectedRow_presentation he]
  cases M.selectedRow k b ρ u with
  | none => rfl
  | some n => exact M.row_presentation n k b ρ σ u he

/-- The selected index has measurable fibers for any measurable earlier-record
selector on the actual ensemble. The fiber over `none` is total refusal. -/
theorem measurableSet_selectedRow {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (V : Ensemble x.H Y) (k : Command) (b : Label) {u : Y → Record} (hu : Measurable u)
    (j : Option ℕ) : MeasurableSet {y | M.selectedRow k b (V.state y) (u y) = j} := by
  let R := fun n : ℕ => {y : Y | M.row n k b (V.state y) (u y) = none}
  have hR (n : ℕ) : MeasurableSet (R n) := (M.row_observable n Y V k b u hu).1
  cases j with
  | none =>
    rw [show {y | M.selectedRow k b (V.state y) (u y) = none} = ⋂ n, R n by
      ext y
      simp only [mem_ofPred_eq, M.selectedRow_none, mem_iInter, R]]
    exact MeasurableSet.iInter hR
  | some n =>
    rw [show {y | M.selectedRow k b (V.state y) (u y) = some n} =
        (R n)ᶜ ∩ ⋂ (j : ℕ) (_ : j < n), R j by
      ext y
      simp only [mem_ofPred_eq, M.selectedRow_some, mem_inter_iff, mem_compl_iff, mem_iInter, R]]
    exact (hR n).compl.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hR j)

private theorem measurable_quote {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (V : Ensemble x.H Y) (k : Command) (b : Label) {u : Y → Record} (hu : Measurable u)
    (price : Request x.H → ℝ)
    (hprice : ∀ n, Measurable (fun y =>
      ((M.row n k b (V.state y) (u y)).map price).getD 0)) :
    Measurable (fun y => ((M.answer k b (V.state y) (u y)).map price).getD 0) := by
  let : MeasurableSpace (Option ℕ) := ⊤
  let : MeasurableSingletonClass (Option ℕ) := ⟨fun _ => trivial⟩
  have hi : Measurable (fun y => M.selectedRow k b (V.state y) (u y)) :=
    measurable_to_countable' fun j => M.measurableSet_selectedRow V k b hu j
  let quote := fun (p : Y × Option ℕ) =>
    ((p.2.bind fun n => M.row n k b (V.state p.1) (u p.1)).map price).getD 0
  have hq : Measurable quote := measurable_from_prod_countable_left fun j => by
    cases j with
    | none => exact measurable_const
    | some n => exact hprice n
  exact hq.comp (measurable_id.prodMk hi)

theorem answer_observable : observable M.answer := by
  intro Y _ _ V k b u hu
  refine ⟨?_, M.measurable_quote V k b hu Request.peak
    (fun n => (M.row_observable n Y V k b u hu).2.1),
    M.measurable_quote V k b hu Request.work
      (fun n => (M.row_observable n Y V k b u hu).2.2)⟩
  simpa only [mem_ofPred_eq, M.answer_none, M.selectedRow_none] using
    M.measurableSet_selectedRow V k b hu none

/-- A request is granted precisely when its own input selects a row that
returns it and every preceding row refuses that input. -/
theorem selects_iff {k : Command} {r : Request x.H} :
    Selects M.answer k r ↔ ∃ n, M.row n k r.background r.stock r.history = some r ∧
      ∀ j < n, M.row j k r.background r.stock r.history = none :=
  M.answer_some

/-- The grant graph induced by the menu fits the existing installation interface. -/
def policy : RequestPolicy x where
  admits := Selects M.answer
  single := by
    intro k r s hr hs hb hρ hu
    unfold Selects at hr hs
    rw [hb, hρ, hu, hs] at hr
    exact (Option.some.inj hr).symm
  presentation := by
    intro k r σ he
    change M.answer k r.background σ r.history = some {r with stock := σ} ↔
      M.answer k r.background r.stock r.history = some r
    rw [M.answer_presentation he]
    constructor
    · intro h
      cases hr : M.answer k r.background r.stock r.history with
      | none => simp [hr] at h
      | some s =>
        rw [hr, Option.map_some, Option.some.injEq] at h
        have hstock := (M.answer_inputs hr).2.1
        have e := congrArg (fun q : Request x.H => {q with stock := r.stock}) h
        change {s with stock := r.stock} = r at e
        rw [← hstock] at e
        exact congrArg some e
    · intro h
      rw [h, Option.map_some]

theorem policy_answer : M.policy.answer = M.answer := by
  funext k b ρ u
  cases h : M.answer k b ρ u with
  | none =>
    apply M.policy.answer_none.mpr
    rintro ⟨r, hr, hb, hρ, hu⟩
    change M.answer k r.background r.stock r.history = some r at hr
    rw [hb, hρ, hu, h] at hr
    contradiction
  | some r =>
    obtain ⟨hb, hρ, hu⟩ := M.answer_inputs h
    apply M.policy.answer_some.mpr
    refine ⟨?_, hb, hρ, hu⟩
    change M.answer k r.background r.stock r.history = some r
    rwa [hb, hρ, hu]

theorem policy_observable : observable M.policy.answer := by
  rw [M.policy_answer]
  exact M.answer_observable

end ObservableMenu
end QG.Scalar.Integration
