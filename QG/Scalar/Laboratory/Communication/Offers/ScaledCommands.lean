import QG.Scalar.Laboratory.Communication.Offers.ScaledCircle
import QG.Canonical.CheckPorts

/-! The command table has the original steps and every physical slot
is rescaled by the same positive stage factor. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledCommands

open ScalarModel ScalarModel.Lab ScaledCircle
open QG.Canonical.Timing

theorem link_scale (L : ℝ) (n : ℕ) : link L n = L * link 1 n := by
  unfold link
  ring

theorem cell_scale (L : ℝ) (n : ℕ) : cell L n = L * cell 1 n := by
  rw [cell, cell, link_scale]
  ring

theorem guard_scale (s : Program) (L : ℝ) : ScalarModel.Lab.guard s L = L * ScalarModel.Lab.guard s 1 := by
  unfold ScalarModel.Lab.guard
  split_ifs <;> ring

theorem offer_scale (s : Program) (L : ℝ) (n : ℕ) : offer s L n = L * offer s 1 n := by
  cases h : s.trial <;> simp only [offer, h, guard_scale s L, link_scale L] <;> ring

theorem terminal_scale (s : Program) (L : ℝ) (n : ℕ) (k : Use) :
    terminal s L n k = L * terminal s 1 n k := by
  unfold terminal
  rw [guard_scale s L, cell_scale L]
  ring

private theorem slot_scale (s : Program) (L : ℝ) (n r : ℕ) :
    slot s L n r = scaleSlot L (slot s 1 n r) := by
  unfold slot
  split_ifs
  all_goals
    apply Prod.ext <;> simp only [scaleSlot, link_scale L] <;> ring

private theorem transit_scale (s : Program) (L : ℝ) (n : ℕ) :
    (ScalarModel.Lab.guard s L - link L n, link L n / 4) =
      scaleSlot L (ScalarModel.Lab.guard s 1 - link 1 n, link 1 n / 4) := by
  apply Prod.ext <;> simp only [scaleSlot, guard_scale s L, link_scale L] <;> ring

private theorem delivery_scale (s : Program) (L : ℝ) (n : ℕ) :
    delivery s L n = scaleSlot L (delivery s 1 n) := by
  apply Prod.ext <;> simp only [delivery, scaleSlot, guard_scale s L, link_scale L] <;> ring

private theorem gate_scale (s : Program) (L : ℝ) (n : ℕ) (b : Bool) :
    gate s L n b = scaleSlot L (gate s 1 n b) := by
  apply Prod.ext <;> simp only [gate, scaleSlot, guard_scale s L, cell_scale L] <;> ring

theorem schedule_scale (s : Program) (L : ℝ) (n : ℕ) :
    schedule s L n = (schedule s 1 n).map (scaleSlot L) := by
  unfold schedule
  simp only [List.map_append]
  split_ifs <;> simp only [List.map_ofFn, Function.comp_def, List.map_cons, List.map_nil] <;>
    simp only [slot_scale s L, transit_scale s L, delivery_scale s L, gate_scale s L]

theorem commands_scale (s : Program) (L : ℝ) (n : ℕ) :
    commands s L n = (commands s 1 n).map (scaleSlot L) := by
  unfold commands includeBlank
  split_ifs <;> simp only [List.map_cons, delivery_scale s L, schedule_scale s L]

theorem whenRead_scale (z : Check) (L : ℝ) (n : ℕ) (k : Use) :
    z.whenRead L n k = L * z.whenRead 1 n k := by
  unfold Check.whenRead
  split_ifs
  · rw [link_scale L, cell_scale L]
    ring
  · exact terminal_scale z.site L n k

theorem whenOffered_scale (z : Check) (L : ℝ) (n : ℕ) (direct : Bool) :
    z.whenOffered L n direct = L * z.whenOffered 1 n direct := by
  cases h : z.port <;> cases direct <;>
    simp only [Check.whenOffered, h, Bool.false_eq_true, ite_false, ite_true,
      link_scale L, cell_scale L, guard_scale z.site L] <;> ring

variable {ι : Type}

theorem steps_scale (z : Check) (R : Wiring ι) (side : Rails ι) (L : ℝ) (n : ℕ) :
    z.steps R side L n = (z.steps R side 1 n).map (Prod.map id (scaleSlot L)) := by
  cases h : z.port <;> simp only [Check.steps, h, List.map_append, List.map_ofFn,
    List.map_cons, List.map_nil, Prod.map_apply, id_eq, Function.comp_def]
  case standby => simp only [slot_scale z.site L]
  all_goals
    split_ifs <;> simp only [List.map_cons, List.map_nil, Prod.map_apply, id_eq,
      transit_scale z.site L, delivery_scale z.site L, gate_scale z.site L]

theorem steps_operations_scale (z : Check) (R : Wiring ι) (side : Rails ι) (L : ℝ) (n : ℕ) :
    (z.steps R side L n).map Prod.fst = (z.steps R side 1 n).map Prod.fst := by
  rw [steps_scale, List.map_map]
  rfl

theorem steps_slots_scale (z : Check) (R : Wiring ι) (side : Rails ι) (L : ℝ) (n : ℕ) :
    (z.steps R side L n).map Prod.snd = ((z.steps R side 1 n).map Prod.snd).map (scaleSlot L) := by
  rw [steps_scale, List.map_map, List.map_map]
  rfl

end QG.Scalar.Measurements.Laboratory.ScaledCommands
