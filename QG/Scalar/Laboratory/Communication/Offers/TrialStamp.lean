import QG.Scalar.Laboratory.Communication.Offers.PassageMeshes
import QG.Scalar.Measurements.Survey.Apparatus.PilotTrigger

/-! The physical terminal dial pass implies the exact main and trial
stamp events, on the unmonitored outputs. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing MeasureTheory
open scoped Classical

open private measurable_stamp_list from QG.Scalar.Laboratory.Controls.Stamp
open private terminalClock_offset from QG.Scalar.Measurements.Survey.Apparatus.PilotTrigger

theorem trialStamp_measurable (S : ℝ) (n : ℕ) (tag : ℤ) (stop : ℝ)
    (slots : List (ℝ × ℝ)) : Measurable (trialStamp S n tag stop slots) := by
  unfold trialStamp
  exact (measurable_stamp_list S stop n slots).ite
    (QG.Scalar.Laboratory.measurableSet_passes n _ 1) measurable_const

theorem endClock_resolution_of_width {S δ : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 0 < n) (hWidth : 2*S/(n : ℝ)^4 < δ * window S n) :
    S * resolution n 7 ≤ δ * window S n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hPow : (n : ℝ)^4 ≤ (n : ℝ)^5 := pow_le_pow_right₀ hn₁ (by decide)
  calc
    S * resolution n 7 = S / (n : ℝ)^5 := by
      norm_num [resolution, zpow_neg, div_eq_mul_inv]
    _ ≤ S / (n : ℝ)^4 := div_le_div_of_nonneg_left hS.le (pow_pos hn₀ 4) hPow
    _ ≤ 2*S/(n : ℝ)^4 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := hWidth.le

private theorem trialClock_offset {S δ stop : ℝ} {n : ℕ} {tag : ℤ} {y : Values}
    (hS : 0 < S) (hRes : S * resolution n 7 ≤ δ * window S n)
    (hy : passes n y (targetRow S tag (fun _ => 1) stop) 1) :
    |S * (y 7 / gain n - 1/2) - stop| ≤ δ * window S n := by
  have hu := hy 7
  norm_num [targetRow] at hu
  have hEq : S * (y 7 / gain n - 1/2) - stop =
      S * (y 7 / gain n - (stop / S + 1/2)) := by
    field_simp [hS.ne']
    ring
  rw [hEq, abs_mul, abs_of_pos hS]
  exact (mul_le_mul_of_nonneg_left hu hS.le).trans hRes

private theorem stampEvent_of_onTime (s : Program) {S δ : ℝ} {n : ℕ} {r : Stamp}
    (h : onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i)) :
    r ∈ stampEvent (δ * window S n) ((due s S n).map Prod.fst) := by
  unfold onTime at h
  rw [List.forall₂_iff_get] at h
  simp only [List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn] at h
  obtain ⟨hLen, hDates⟩ := h
  refine ⟨by simpa only [List.length_map] using hLen, fun i => ?_⟩
  have hi : i.val < (due s S n).length := by
    simpa only [List.length_map] using i.isLt
  have hi' : i.val < r.1 := by rwa [hLen]
  simpa only [List.get_eq_getElem, List.getElem_map] using hDates i.val hi' hi

/-- A passing trial dial returns exactly the shifted list of due slots,
using the same command cutoff even for standby and for an empty list. -/
theorem trialStamp_mem_endEvent (z : Check) (W : Wiring ι) (side : Rails ι)
    {S δ : ℝ} {n : ℕ} {tag : ℤ} {y : Values} (hS : 0 < S) (hn : 4 ≤ n)
    (hzLocal : z.local) (hδ : δ ≤ 1) (hRes : S * resolution n 7 ≤ δ * window S n)
    (hPass : passes n y (targetRow S tag (fun _ => 1) (z.whenRead S n .second)) 1) :
    let stop := z.whenRead S n .second
    let slots := (z.steps W side S n).map Prod.snd
    trialStamp S n tag stop slots y ∈
      stampEvent (δ * window S n) ((slots.filter fun b => decide (b.1 ≤ stop)).map Prod.fst) := by
  let stop := z.whenRead S n .second
  let slots := (z.steps W side S n).map Prod.snd
  let now := S * (y 7 / gain n - 1/2)
  let due := slots.filter fun b => decide (b.1 ≤ stop)
  have hOffset : |now - stop| ≤ δ * window S n := trialClock_offset hS hRes hPass
  have hWin : 0 ≤ window S n := by unfold window cell link; positivity
  have hNow := hOffset.trans (mul_le_of_le_one_left hWin hδ)
  have hFilter : (slots.filter fun b => decide (b.1 ≤ now)) = due := by
    apply List.filter_congr
    intro b hb
    have hCut : b.1 ≤ now ↔ b.1 ≤ stop :=
      trial_command_terminal_cutoff z W side hS hn hzLocal hNow hb
    by_cases h : b.1 ≤ now
    · simp [h, hCut.mp h]
    · have hStop : ¬ b.1 ≤ stop := fun h' => h (hCut.mpr h')
      simp [h, hStop]
  change trialStamp S n tag stop slots y ∈ stampEvent (δ * window S n) (due.map Prod.fst)
  unfold trialStamp
  dsimp only
  rw [ite_eq_left hPass, show slots.filter (fun b => decide (b.1 ≤ now)) = due from hFilter]
  refine ⟨by simp [encodeStamp], fun i => ?_⟩
  have hi : i.val < due.length := by simpa only [List.length_map] using i.isLt
  change |(encodeStamp (due.map fun b => b.1 - (now-stop))).2 i.val -
    (due.map Prod.fst).get i| ≤ _
  simp only [encodeStamp, List.get_eq_getElem, List.getElem_map, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  simpa only [sub_sub_cancel_left, abs_neg] using hOffset

private theorem endEvent_probability {H : Hilbert} (D : Spectral H Values) (ρ : State H)
    {read : Values → Stamp} (hRead : Measurable read) {width : ℝ} {dates : List ℝ}
    {n : ℕ} {target : Values} {ε : ℝ}
    (hPass : ∀ y, passes n y target 1 → read y ∈ stampEvent width dates)
    (hCover : 1 - ε ≤ probability ρ (D.P {y | passes n y target 1})) :
    1 - ε ≤ probability ρ (D.P (read ⁻¹' stampEvent width dates)) := by
  have hm := (measurableSet_stampEvent width dates).preimage hRead
  have hsub : {y | passes n y target 1} ⊆ read ⁻¹' stampEvent width dates := hPass
  unfold probability at hCover ⊢
  rw [Witness.readProjection _ _ (QG.Scalar.Laboratory.measurableSet_passes n target 1), Complex.ofReal_re] at hCover
  rw [Witness.readProjection _ _ hm, Complex.ofReal_re]
  exact hCover.trans (measureReal_mono hsub)

variable {c : Constants} {x : Realized c} {w : Field x} {ι β : Type}
  [Fintype ι] [Fintype β] {A : OscFrame w ι} {press : β → (ι → ℕ) → ι → ℕ}

omit [Fintype ι] in
theorem trialStamp_probability (z : Check) (W : Wiring ι) (side : Rails ι)
    (P : TrialGrid A) (ρ : State x.H) {S δ ε : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) (hzLocal : z.local) (hδ : δ ≤ 1)
    (hRes : S * resolution n 7 ≤ δ * window S n)
    (hCover : 1 - ε ≤ probability ρ (P.endDials.joint.P
      {y | passes n y (targetRow S P.endTag (fun _ => 1) (z.whenRead S n .second)) 1})) :
    let stop := z.whenRead S n .second
    let slots := (z.steps W side S n).map Prod.snd
    let event := stampEvent (δ * window S n) ((slots.filter fun b => decide (b.1 ≤ stop)).map Prod.fst)
    1 - ε ≤ probability ρ (P.endDials.joint.P (trialStamp S n P.endTag stop slots ⁻¹' event)) :=
  endEvent_probability P.endDials.joint ρ (trialStamp_measurable _ _ _ _ _)
    (fun _ hy => trialStamp_mem_endEvent z W side hS hn hzLocal hδ hRes hy) hCover

omit [Fintype ι] in
/-- The same trial stamp effect on the true physical output, for any
input with the prescribed end-dial probability on its reached state. -/
theorem trialStamp_output_probability (z : Check) (W : Wiring ι) (side : Rails ι)
    (P : TrialGrid A) (o : Fresh A press) (input : State (Register β)) (ρ : State x.H)
    {S t δ ε : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n) (hzLocal : z.local) (hδ : δ ≤ 1)
    (hRes : S * resolution n 7 ≤ δ * window S n)
    (hReduced : Reduced (o.output (z.whenRead S n .second - t)) input ρ)
    (hCover : 1 - ε ≤ probability ρ (P.endDials.joint.P
      {y | passes n y (targetRow S P.endTag (fun _ => 1) (z.whenRead S n .second)) 1})) :
    let stop := z.whenRead S n .second
    let slots := (z.steps W side S n).map Prod.snd
    let event := stampEvent (δ * window S n) ((slots.filter fun b => decide (b.1 ≤ stop)).map Prod.fst)
    1 - ε ≤ probability input (o.output (stop - t)
      (P.endDials.joint.P (trialStamp S n P.endTag stop slots ⁻¹' event))) := by
  have h := trialStamp_probability z W side P ρ hS hn hzLocal hδ hRes hCover
  unfold probability at h ⊢
  dsimp only
  rw [← hReduced]
  exact h

omit [Fintype ι] in
/-- The same probability on the entire unmonitored joint output, with
the identity on the retained flag leg. -/
theorem trialStamp_joint_probability (z : Check) (W : Wiring ι) (side : Rails ι)
    (P : TrialGrid A) (o : Fresh A press) (input : State (Register β)) (ρ : State x.H)
    {S t δ ε : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n) (hzLocal : z.local) (hδ : δ ≤ 1)
    (hRes : S * resolution n 7 ≤ δ * window S n)
    (hReduced : Reduced (o.output (z.whenRead S n .second - t)) input ρ)
    (hCover : 1 - ε ≤ probability ρ (P.endDials.joint.P
      {y | passes n y (targetRow S P.endTag (fun _ => 1) (z.whenRead S n .second)) 1}))
    {actual : Pull (Register β) o.joint}
    (hActual : FullFlags o.supply o.split o.split
      (waitMap x ((z.whenRead S n .second - t) * c.length)) actual) :
    let stop := z.whenRead S n .second
    let slots := (z.steps W side S n).map Prod.snd
    let event := stampEvent (δ * window S n) ((slots.filter fun b => decide (b.1 ≤ stop)).map Prod.fst)
    1 - ε ≤ probability input
      (actual (o.split.left.pull (P.endDials.joint.P (trialStamp S n P.endTag stop slots ⁻¹' event)) *
        o.split.right.pull 1)) := by
  dsimp only
  rw [hActual.2.2, o.split.right.total, mul_one]
  convert trialStamp_output_probability z W side P o input ρ hS hn hzLocal hδ hRes hReduced hCover using 2
  simp only [Fresh.output, Function.comp_apply, mul_comm]

/-- The actual main trigger uses the exact stamp-event set of
`Timing.Confidence`. The lower bound retains the given dial budget. -/
theorem mainStamp_output_probability (T : Installation w ι) (s : Program)
    (D : Dials T.modes (T.output s)) (input : State (Register ScalarModel.Lab.Letter)) (ρ : State x.H)
    {S t δ ε : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) (hdiv : 4 ∣ n) (hδ : δ ≤ 1)
    (hRes : S * resolution n 7 ≤ δ * window S n)
    (hPrinted : printedTimes D s S n (T.label s+1) (commands s S n) (T.triggers s))
    (hReduced : Reduced ((T.openAt s t).localOutput (terminal s S n .second - t)) input ρ)
    (hCover : 1 - ε ≤ probability ρ (D.joint.P
      {y | passes n y (targetRow S (T.label s+1) (fun _ => 1) (terminal s S n .second)) 1})) :
    let event := stampEvent (δ * window S n) ((due s S n).map Prod.fst)
    1 - ε ≤ probability input ((T.openAt s t).localOutput (terminal s S n .second - t)
      (((T.triggers s).event 0 event).pull 1)) := by
  let event := stampEvent (δ * window S n) ((due s S n).map Prod.fst)
  have h := endEvent_probability D.joint ρ hPrinted.1 (dates := (due s S n).map Prod.fst)
    (width := δ * window S n) (fun _ hy => stampEvent_of_onTime s
      (QG.Scalar.Laboratory.onTime_stamp s hS hn hdiv hδ hy (terminalClock_offset hS hRes hy))) hCover
  change 1 - ε ≤ probability input ((T.openAt s t).localOutput (terminal s S n .second - t)
    (((T.triggers s).event 0 event).pull 1))
  unfold probability at h ⊢
  rw [← hReduced, hPrinted.2 event (measurableSet_stampEvent _ _)]
  exact h

end QG.Scalar.Measurements.Laboratory
