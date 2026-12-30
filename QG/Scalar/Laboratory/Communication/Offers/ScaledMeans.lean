import QG.Scalar.Laboratory.Communication.Offers.ScaledCommands
import QG.Scalar.Laboratory.Communication.Offers.Equipment

/-! Exact scaling of normalized pilot programmes and opening symbols. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledMeans

open ScalarModel ScalarModel.Lab Canonical.Timing ScaledCommands
open QG.Scalar.Laboratory
open private trialSwitch from QG.Scalar.Laboratory.Communication.Offers.StageLighting
open private pilotMeans siteRow terminalPilotSwitch from QG.Scalar.Measurements.Survey.Apparatus.PilotLighting
open private openingError from QG.Scalar.Laboratory.Controls.LabOpeningAngle

theorem pilotSwitch_scale {L : ℝ} (hL : L ≠ 0) (enabled : Bool) (t d u : ℝ) :
    pilotSwitch enabled (L*t) (L*d) (L*u) = pilotSwitch enabled t d u := by
  rw [pilotSwitch, pilotSwitch, ← mul_sub, mul_div_mul_left _ _ hL]

theorem targetRow_scale {L : ℝ} (hL : L ≠ 0) (tag : ℤ) (u v : ℝ → ℝ)
    (t : ℝ) (h : u (L*t) = v t) :
    targetRow L tag u (L*t) = targetRow 1 tag v t := by
  ext i
  have hDate : L*t/L = t := by simpa only [mul_comm L t] using mul_div_cancel_right₀ t hL
  fin_cases i <;> simp [targetRow, hDate, h]

theorem entrySwitch_scale {L : ℝ} (hL : L ≠ 0) (z : Check) (n : ℕ) (direct : Bool) (t : ℝ) :
    StageLighting.entrySwitch z L n direct (L*t) = StageLighting.entrySwitch z 1 n direct t := by
  rw [StageLighting.entrySwitch, StageLighting.entrySwitch, whenOffered_scale z L, cell_scale L]
  exact pilotSwitch_scale hL _ _ _ _

theorem endSwitch_scale {L : ℝ} (hL : L ≠ 0) (z : Check) (n : ℕ) (t : ℝ) :
    StageLighting.endSwitch z L n (L*t) = StageLighting.endSwitch z 1 n t := by
  rw [StageLighting.endSwitch, StageLighting.endSwitch, whenRead_scale z L, cell_scale L]
  exact pilotSwitch_scale hL _ _ _ _

theorem trialMeans_scale {n : ℕ} (hn : 4 ≤ n) (z : Check) {L : ℝ} (hL : L ≠ 0) :
    StageLighting.trialMeans hn z L = StageLighting.trialMeans hn z 1 := by
  ext k t
  unfold StageLighting.trialMeans
  apply Finset.sum_congr rfl
  rintro ⟨r, i⟩ _
  simp only [one_mul]
  split_ifs <;> try rfl
  have hSwitch : trialSwitch z L n r (L*t) = trialSwitch z 1 n r t := by
    cases r with
    | none => exact endSwitch_scale hL z n t
    | some direct => exact entrySwitch_scale hL z n direct t
  rw [targetRow_scale hL _ _ _ _ hSwitch]

theorem mainSourceSwitch_scale {L : ℝ} (hL : L ≠ 0) (s : Program) (n : ℕ) (t : ℝ) :
    mainSourceSwitch s L n (L*t) = mainSourceSwitch s 1 n t := by
  rw [mainSourceSwitch, mainSourceSwitch, offer_scale s L, cell_scale L]
  exact pilotSwitch_scale hL _ _ _ _

private theorem siteRow_scale {L : ℝ} (hL : L ≠ 0) (s : Program) (n : ℕ)
    (site : MainPilotSite n) (t : ℝ) :
    siteRow s L n site (L*t) = siteRow s 1 n site t := by
  cases site <;> simp only [siteRow] <;> apply targetRow_scale hL
  · exact mainSourceSwitch_scale hL s n t
  · rw [terminalPilotSwitch, terminalPilotSwitch, terminal_scale s L, cell_scale L]
    exact pilotSwitch_scale hL _ _ _ _
  · rfl

theorem mainLayout_means_scale {c : Constants} {x : Realized c} {w₀ w : Field x}
    {n : ℕ} {s : Program} {T₀ : Installation w₀ (StageIndex n)}
    {T : Installation w (StageIndex n)} (M₀ : MainPilotLayout T₀ s n) (M : MainPilotLayout T s n)
    (hAddress : M.address = M₀.address) {L : ℝ} (hL : L ≠ 0) :
    (M.withLighting L).grid.y = (M₀.withLighting 1).grid.y := by
  ext k t
  change pilotMeans M L k t = pilotMeans M₀ 1 k t
  simp only [pilotMeans, hAddress, one_mul, siteRow_scale hL]

theorem measuredMain_means_scale {c : Constants} {x : Realized c} {w₀ w : Field x}
    {n : ℕ} {L : ℝ} (E₀ : Equipment w₀ 1 n) (E : Equipment w L n)
    (install₀ install : Program → State x.H) (s : Program) :
    (E.grid install s).y = (E₀.grid install₀ s).y := by
  exact mainLayout_means_scale _ _ rfl E.hS.ne'

theorem labOpeningAngle_scale {L : ℝ} (hL : L ≠ 0) (n : ℕ) (tag : ℤ) (t : ℝ) :
    labOpeningAngle n L tag (L*t) = labOpeningAngle n 1 tag t := by
  have hRow := targetRow_scale hL tag (fun _ => 1) (fun _ => 1) t rfl
  funext y
  simp only [labOpeningAngle, openingError, hRow]

end QG.Scalar.Measurements.Laboratory.ScaledMeans
