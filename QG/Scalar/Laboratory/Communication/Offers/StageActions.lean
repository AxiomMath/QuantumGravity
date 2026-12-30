import QG.Scalar.Laboratory.Communication.Offers.StageLayout
import QG.Scalar.Laboratory.Controls.LabGateInvolution
import QG.Scalar.Laboratory.Controls.Calendar

/-! Validity and timing of the actual stages and calibration steps. -/

noncomputable section

open Set
open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.Timing
open QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Laboratory.StageActions

variable {n : ℕ}

private theorem rail_row_injective {ι : Type} {I : Rails ι} (h : live I) (t : Bool) :
    Function.Injective (I t) := by
  intro b d he
  exact congrArg Prod.snd (h (show Function.uncurry I (t, b) = Function.uncurry I (t, d) from he))

private theorem rail_rows_disjoint {ι : Type} {I : Rails ι} (h : live I) :
    Disjoint (Set.range (I false)) (Set.range (I true)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨b, hb⟩ ⟨d, hd⟩
  have he := h (show Function.uncurry I (false, b) = Function.uncurry I (true, d) from hb.trans hd.symm)
  cases he

private theorem writer_row_injective (sender k b : Bool) :
    Function.Injective (StageLayout.writers (n := n) sender k b) := by
  intro i j he
  have h := StageLayout.writers_injective sender
    (show StageLayout.writers (n := n) sender k b i = StageLayout.writers sender k b j from he)
      (a₁ := (k, b, i)) (a₂ := (k, b, j))
  exact congrArg (fun a : Bool × Bool × Fin 4 => a.2.2) h

private theorem writer_rows_disjoint (sender : Bool) {k b l d : Bool} (h : (k, b) ≠ (l, d)) :
    Disjoint (Set.range (StageLayout.writers (n := n) sender k b))
      (Set.range (StageLayout.writers sender l d)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i, hi⟩ ⟨j, hj⟩
  have he := StageLayout.writers_injective sender (a₁ := (k, b, i)) (a₂ := (l, d, j)) (hi.trans hj.symm)
  exact h (congrArg (fun a : Bool × Bool × Fin 4 => (a.1, a.2.1)) he)

private theorem rail_writer_rows_disjoint (r : StageRail n) (sender t k b : Bool) :
    Disjoint (Set.range (StageLayout.rail r t)) (Set.range (StageLayout.writers sender k b)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, hu⟩ ⟨i, hi⟩
  exact Set.disjoint_left.mp (StageLayout.rail_writers_disjoint r sender) ⟨(t, u), hu⟩ ⟨(k, b, i), hi⟩

private theorem copy_separated (sender : Bool) : labStepSeparated (.copy (StageLayout.writers (n := n) sender)) := by
  refine ⟨writer_row_injective sender true, fun k => writer_rows_disjoint sender (by intro he; cases he), ?_⟩
  rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
  exact ⟨⟨writer_rows_disjoint sender (by decide), writer_rows_disjoint sender (by decide)⟩,
    ⟨writer_rows_disjoint sender (by decide), writer_rows_disjoint sender (by decide)⟩⟩

private theorem detect_separated (r : StageRail n) (sender : Bool) (basis : Bool → Fin 3) :
    labStepSeparated (.detect basis (StageLayout.rail r) (StageLayout.writers sender)) := by
  refine ⟨rail_row_injective (StageLayout.rail_live r), writer_row_injective sender false,
    fun s => rail_writer_rows_disjoint r sender s false s, ?_⟩
  rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
  exact ⟨⟨rail_rows_disjoint (StageLayout.rail_live r), rail_writer_rows_disjoint r sender false false true⟩,
    ⟨(rail_writer_rows_disjoint r sender true false false).symm, writer_rows_disjoint sender (by decide)⟩⟩

private theorem port_transfer_separated (s : Program) {u v : Use} (h : u ≠ v) :
    labStepSeparated (.transfer ((StageLayout.wiring n).port s u) ((StageLayout.wiring n).port s v)) :=
  ⟨StageLayout.rail_live _, StageLayout.rail_live _, StageLayout.rail_separate (fun he =>
    h (StageLayout.portIndex_injective (congrArg Prod.snd (Sum.inr.inj he))))⟩

private theorem relay_transfer_separated (i : Fin n) :
    labStepSeparated (.transfer ((StageLayout.wiring n).chain i.val) ((StageLayout.wiring n).chain (i.val + 1))) :=
  ⟨StageLayout.station_live i.val, StageLayout.station_live (i.val + 1),
    StageLayout.station_separate (by omega) i.isLt (by omega)⟩

private theorem landing_separated (s : Program) :
    labStepSeparated (.transfer ((StageLayout.wiring n).stage s) ((StageLayout.wiring n).port s .entry)) :=
  ⟨StageLayout.rail_live _, StageLayout.rail_live _, StageLayout.stage_port_separate s .entry⟩

private theorem side_transfer_separated (s : Program) :
    labStepSeparated (.transfer (StageLayout.side (s.trial == .sender)) ((StageLayout.wiring n).stage s)) :=
  ⟨StageLayout.rail_live _, StageLayout.rail_live _, StageLayout.side_stage_separate s⟩

private theorem first_write_separated (s : Program) :
    labStepSeparated (if s.coherent then Step.transfer ((StageLayout.wiring n).port s .entry)
      ((StageLayout.wiring n).port s .first) else
      Step.detect s.basis ((StageLayout.wiring n).port s .entry) ((StageLayout.wiring n).memories s)) := by
  split
  · exact port_transfer_separated s (by decide)
  · exact detect_separated _ _ _

private theorem second_write_separated (s : Program) :
    labStepSeparated (if s.coherent then Step.transfer ((StageLayout.wiring n).port s .first)
      ((StageLayout.wiring n).port s .second) else Step.copy ((StageLayout.wiring n).memories s)) := by
  split
  · exact port_transfer_separated s (by decide)
  · exact copy_separated _

private theorem program_separated (s : Program) {a : Step (StageIndex n)}
    (ha : a ∈ program (StageLayout.wiring n) s n) : labStepSeparated a := by
  unfold program at ha
  simp only [List.mem_append] at ha
  rcases ha with (ha | ha) | ha
  · cases hs : s.trial <;> simp only [hs] at ha
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact relay_transfer_separated i
    · simp at ha
    · simp at ha
    · obtain rfl := List.mem_singleton.mp ha
      have hEq : (StageLayout.wiring n).origin s = StageLayout.side (n := n) (s.trial == .sender) := by
        simp only [StageLayout.wiring, StageLayout.origin, hs]
        rfl
      rw [hEq]
      exact side_transfer_separated s
  · split_ifs at ha
    · obtain rfl := List.mem_singleton.mp ha
      exact landing_separated s
    · simp at ha
  · by_cases hw : s.writer = true <;> by_cases hc : s.coherent = true <;> simp [hw, hc] at ha
    · rcases ha with rfl | rfl
      · exact port_transfer_separated s (by decide)
      · exact port_transfer_separated s (by decide)
    · rcases ha with rfl | rfl
      · exact detect_separated _ _ _
      · exact copy_separated _

/-- The actual main list includes a blank landing before either local input. -/
theorem main_separated (s : Program) {a : Step (StageIndex n)}
    (ha : a ∈ actions (StageLayout.wiring n) s n) : labStepSeparated a := by
  unfold actions includeBlank at ha
  split_ifs at ha
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact landing_separated s
    · exact program_separated s ha
  · exact program_separated s ha

/-- The actual main gate and command lists have the same length, including
both blank staging commands and the paired second writing command. -/
theorem main_matched (s : Program) (S : ℝ) :
    (commands s S n).length = (actions (StageLayout.wiring n) s n).length := by
  cases hs : s.trial <;> by_cases hw : s.writer = true <;> by_cases hc : s.coherent = true <;>
    simp [commands, actions, includeBlank, schedule, program, hs, hw, hc]

/-- The trial uses the same transferred relays, actual side and stage,
and the appropriate optional writes, including the empty last tests. -/
theorem trial_separated (z : Check) (S : ℝ) {a : Step (StageIndex n)}
    (ha : a ∈ (z.steps (StageLayout.wiring n) (StageLayout.side (z.site.trial == .sender)) S n).map Prod.fst) :
    labStepSeparated a := by
  let s := z.site
  have hSecond (hx : a ∈ (if z.second then [if s.coherent then
      Step.transfer ((StageLayout.wiring n).port s .first) ((StageLayout.wiring n).port s .second)
      else Step.copy ((StageLayout.wiring n).memories s)] else [])) : labStepSeparated a := by
    by_cases h : z.second = true
    · rw [ite_eq_left h] at hx
      obtain rfl := List.mem_singleton.mp hx
      exact second_write_separated s
    · simp [h] at hx
  cases hz : z.port with
  | standby =>
    simp only [Check.steps, hz, List.map_ofFn] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact relay_transfer_separated i
  | paired =>
    simp only [Check.steps, hz, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ((rfl | rfl) | ha) | ha
    · exact side_transfer_separated s
    · exact landing_separated s
    · by_cases hw : z.site.writer = true
      · have he : a = (if s.coherent then Step.transfer ((StageLayout.wiring n).port s .entry)
            ((StageLayout.wiring n).port s .first) else
            Step.detect s.basis ((StageLayout.wiring n).port s .entry) ((StageLayout.wiring n).memories s)) := by
          simpa [hw] using ha
        exact he ▸ first_write_separated s
      · simp [hw] at ha
    · apply hSecond
      by_cases hs : z.second = true <;> simp_all [s]
  | record last | memory last =>
    apply hSecond
    cases last <;> by_cases hs : z.second = true <;> simp_all [Check.steps, s]

theorem main_slots (hn : 4 ≤ n) {S : ℝ} (hS : 0 < S) (s : Program) (i : Fin (commands s S n).length) :
    InteriorSlot S ((commands s S n).get i) :=
  main_commands_interior s hS hn (List.get_mem _ i)

theorem trial_slots (hn : 4 ≤ n) {S : ℝ} (hS : 0 < S) (z : Check)
    (i : Fin ((z.steps (StageLayout.wiring n) (StageLayout.side (z.site.trial == .sender)) S n).map Prod.snd).length) :
    InteriorSlot S (((z.steps (StageLayout.wiring n) (StageLayout.side (z.site.trial == .sender)) S n).map Prod.snd).get i) :=
  calibration_commands_interior z _ _ hS hn (List.get_mem _ i)

theorem trial_matched (z : Check) (S : ℝ) :
    let rows := z.steps (StageLayout.wiring n) (StageLayout.side (z.site.trial == .sender)) S n
    (rows.map Prod.snd).length = (rows.map Prod.fst).length := by simp

end QG.Scalar.Measurements.Laboratory.StageActions
