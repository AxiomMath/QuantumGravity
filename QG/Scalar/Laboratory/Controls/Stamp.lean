import QG.Scalar.Laboratory.Controls.Calendar

/-! The autonomous terminal stamp is measurable, and a clock read
inside a stable cutoff returns exactly one stamp per due command. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Laboratory
open QG.ScalarModel.Lab QG.Canonical.Timing

theorem measurableSet_passes (n : ℕ) (z : Values) (b : ℝ) :
    MeasurableSet {y : Values | passes n y z b} := by
  have he : {y : Values | passes n y z b} =
      ⋂ i : Fin 10, {y : Values | |y i / gain n - z i| ≤ b * resolution n i} := by
    ext y
    simp [passes]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_le (((measurable_pi_apply i).div_const _).sub_const _).abs measurable_const

private theorem encodeStamp_cons (a : ℝ) (l : List ℝ) :
    encodeStamp (a :: l) = ((encodeStamp l).1 + 1, fun n =>
      match n with | 0 => a | m + 1 => (encodeStamp l).2 m) := by
  ext i
  · rfl
  · cases i <;> simp [encodeStamp]

private theorem measurable_stamp_list (S a : ℝ) (n : ℕ) (slots : List (ℝ × ℝ)) :
    let clock := fun y : Values => S * (y 7 / gain n - 1 / 2)
    Measurable (fun y : Values => encodeStamp
      ((slots.filter (fun q => decide (q.1 ≤ clock y))).map (fun q => q.1 - (clock y - a)))) := by
  dsimp
  let clock := fun y : Values => S * (y 7 / gain n - 1 / 2)
  have hClock : Measurable clock :=
    measurable_const.mul ((measurable_pi_apply (7 : Fin 10)).div_const _ |>.sub_const _)
  change Measurable (fun y : Values => encodeStamp
    ((slots.filter (fun q => decide (q.1 ≤ clock y))).map (fun q => q.1 - (clock y - a))))
  induction slots with
  | nil => simpa only [List.filter_nil, List.map_nil] using
      (measurable_const (a := encodeStamp []) : Measurable (fun _ : Values => encodeStamp []))
  | cons slot tail ih =>
    classical
    let read := fun y : Values => encodeStamp
      ((tail.filter (fun q => decide (q.1 ≤ clock y))).map (fun q => q.1 - (clock y - a)))
    let addFirst := fun y : Values => ((read y).1 + 1, fun k =>
      match k with | 0 => slot.1 - (clock y - a) | m + 1 => (read y).2 m)
    have hRead : Measurable read := ih
    have hFirst : Measurable addFirst := by
      apply (hRead.fst.add_const _).prodMk
      apply Measurable.of_eval
      intro k
      cases k with
      | zero => exact measurable_const.sub (hClock.sub_const _)
      | succ m => exact (measurable_pi_apply m).comp hRead.snd
    have hTest : MeasurableSet {y : Values | slot.1 ≤ clock y} :=
      measurableSet_le measurable_const hClock
    have hCase : Measurable (fun y : Values => if slot.1 ≤ clock y then addFirst y else read y) :=
      @Measurable.ite _ _ _ _ _ _ _ (fun _ => inferInstance) hTest hFirst hRead
    convert hCase using 1
    funext y
    by_cases hy : slot.1 ≤ clock y <;> simp [addFirst, read, hy, encodeStamp_cons]

theorem stamp_measurable (s : Program) (S : ℝ) (n : ℕ) (tag : ℤ) (slots : List (ℝ × ℝ)) :
    Measurable (stamp s S n tag slots) := by
  unfold stamp
  exact (measurable_stamp_list S (terminal s S n .second) n slots).ite
    (measurableSet_passes n _ 1) measurable_const

private def decodeStamp (r : Stamp) : List ℝ :=
  List.ofFn fun i : Fin r.1 => r.2 i

private theorem stampList_decode (l : List ℝ) : decodeStamp (encodeStamp l) = l := by
  unfold decodeStamp
  apply List.ext_getElem
  · simp [encodeStamp]
  · intro k hkl hk
    simp [encodeStamp]

/-- Agreement of the read cutoff determines the exact list of reported
commands. The common translation controls every stamp in this list. -/
theorem onTime_stamp_of_offset (s : Program) {S : ℝ} {n : ℕ} {tag : ℤ} {δ : ℝ}
    {y : Values} (hPass : passes n y (targetRow S tag (fun _ => 1) (terminal s S n .second)) 1)
    (hOffset : |S * (y 7 / gain n - 1 / 2) - terminal s S n .second| ≤ δ * window S n)
    (hCutoff : ∀ z ∈ commands s S n,
      z.1 ≤ S * (y 7 / gain n - 1 / 2) ↔ z.1 ≤ terminal s S n .second) :
    let r := stamp s S n tag (commands s S n) y
    onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i) := by
  let now := S * (y 7 / gain n - 1 / 2)
  let a := terminal s S n .second
  have he : (commands s S n).filter (fun z => decide (z.1 ≤ now)) = due s S n := by
    unfold due
    apply List.filter_congr
    intro z hz
    by_cases h : z.1 ≤ now
    · simp [h, (hCutoff z hz).mp h]
    · have hh : ¬ z.1 ≤ terminal s S n .second := fun hh => h ((hCutoff z hz).mpr hh)
      simp [h, hh]
  have hStamp : stamp s S n tag (commands s S n) y =
      encodeStamp ((due s S n).map (fun z => z.1 - (now - a))) := by
    unfold stamp
    rw [ite_eq_left hPass]
    change encodeStamp (((commands s S n).filter (fun z => decide (z.1 ≤ now))).map _) = _
    rw [he]
  change onTime s S n δ (decodeStamp (stamp s S n tag (commands s S n) y))
  rw [hStamp, stampList_decode]
  unfold onTime
  rw [List.forall₂_map_left_iff]
  have hDate (z : ℝ × ℝ) : |z.1 - (now - a) - z.1| ≤ δ * window S n := by
    rw [show z.1 - (now - a) - z.1 = -(now - a) by ring, abs_neg]
    exact hOffset
  generalize due s S n = dates
  induction dates with
  | nil => exact List.Forall₂.nil
  | cons z zs ih => exact List.Forall₂.cons (hDate z) ih

/-- Both occupied and disabled programs retain one terminal stamp per
due command when the terminal pilot passes with the stated time error. -/
theorem onTime_stamp (s : Program) {S : ℝ} {n : ℕ} {tag : ℤ} {δ : ℝ}
    {y : Values} (hS : 0 < S) (hn : 4 ≤ n) (hdiv : 4 ∣ n) (hδ : δ ≤ 1)
    (hPass : passes n y (targetRow S tag (fun _ => 1) (terminal s S n .second)) 1)
    (hOffset : |S * (y 7 / gain n - 1 / 2) - terminal s S n .second| ≤ δ * window S n) :
    let r := stamp s S n tag (commands s S n) y
    onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw : 0 ≤ window S n := by unfold window cell link; positivity
  have hClock := hOffset.trans (mul_le_of_le_one_left hw hδ)
  exact onTime_stamp_of_offset s hPass hOffset fun z hz =>
    command_terminal_cutoff s hS hn hdiv hClock hz

end QG.Scalar.Laboratory
