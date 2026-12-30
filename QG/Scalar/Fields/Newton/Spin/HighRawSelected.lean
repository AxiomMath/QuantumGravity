import QG.Scalar.Fields.Newton.Spin.HighRawPrice
import QG.Scalar.Fields.Newton.Spin.HighRawReduction
import QG.Scalar.Fields.Newton.Spin.HighStagePrice
import QG.Scalar.Integration.Propagation.RegisteredChosenTrial

/-! Stage budgets and logarithmic prices for the selected moving near shells. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open private validStage from QG.Scalar.Fields.Newton.Spin.NewtonWickCost

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Select the common raw-jet budget using only the stage parameters. -/
def highRawBudget (c : Constants) (a : ℝ) (b : ℕ → ℕ) (ℓ : ℕ → ℝ) (j : ℕ) : ℕ → ℝ :=
  if h : 0 < a ∧ validStage (fun k => (b k : ℝ)) ℓ j then
    (high_raw_stage c h.1 b ℓ j h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else fun _ => 1

theorem highRawBudget_one (c : Constants) (a : ℝ) (b : ℕ → ℕ) (ℓ : ℕ → ℝ)
    (j p : ℕ) : 1 ≤ highRawBudget c a b ℓ j p := by
  unfold highRawBudget
  split
  · rename_i h
    exact (high_raw_stage c h.1 b ℓ j h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose_spec.1 p
  · exact le_rfl

/-- The fixed-order graph and propagation price attached to that budget. -/
def highRawCost (c : Constants) (a : ℝ) (b : ℕ → ℕ) (ℓ : ℕ → ℝ) (j p : ℕ) : ℝ :=
  highRawPrice c (highRawBudget c a b ℓ j) (highRawBudget_one c a b ℓ j) p

variable {c : Constants} {A : CollisionData} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
  {L : ℕ → ℝ} {i : ℕ → ℕ}

/-- The lower bound on a near radius makes it tend to infinity. -/
private theorem high_near_radius_top {W : Canonical.RadialDelay.Windows}
    (hL : Tendsto L atTop atTop) (hNear : ∀ᶠ n in atTop, HighNearScale W (L n) (i n)) :
    Tendsto (fun n => scale (i n)) atTop atTop :=
  tendsto_atTop_mono' atTop (hNear.mono fun _ h => h.band.1)
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 98/100)).comp hL)

/-- Eventually the selected stages have all the hypotheses needed
to specialize the six jets to the installed operators. -/
theorem high_raw_selected_valid (S : RadialRegistration.Selection c A)
    (trial : ChosenTrial S.fit completedSectors b ℓ C₀)
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale S.design.windows (L n) (i n)) :
    ∀ᶠ n in atTop, let j := S.design.windows.stage (scale (i n))
      3 ≤ j ∧ 0 < (b j : ℝ) ∧ (b j : ℝ) ≤ (j : ℝ)^18 ∧ 0 < ℓ j ∧ 1 ≤ scale (i n) := by
  have hRadius := high_near_radius_top hL hNear
  have hStage := S.design.windows.unbounded.comp hRadius
  filter_upwards [hStage.eventually_ge_atTop trial.stages.first, hRadius.eventually_ge_atTop 1]
    with n hj hr
  exact ⟨trial.stages.start.trans hj, trial.stages.lower _ hj, trial.stages.upper _ hj,
    trial.stages.widths _ hj, hr⟩

/-- Every selected moving near shell has the six raw jets at the
stage budget, and each fixed-order price is subpower in log L. -/
theorem high_raw_selected (S : RadialRegistration.Selection c A)
    (trial : ChosenTrial S.fit completedSectors b ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highStageRate old (highRawCost c S.blocks.a b ℓ) j ≤ |rate j|)
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale S.design.windows (L n) (i n))
    {f : ℕ → ℝ → Amp}
    (hCurve : ∀ᶠ n in atTop,
      (∀ s, Amplitude (f n s)) ∧
      (∀ s m, Amplitude (weightAmp (labelWeight m) (f n s))) ∧
      Continuous (fun s => ampLp (f n s)) ∧
      (∀ s, Amplitude (toEnergy c (f n s))) ∧
      (∀ s, L n * normAmp (toEnergy c (f n s))^2 ≤ 2*(c.mass*S.blocks.a)*scale (i n))) :
    let j (n : ℕ) := S.design.windows.stage (scale (i n))
    (∀ p, subpower atTop (fun n => Real.log (L n))
      (fun n => highRawCost c S.blocks.a b ℓ (j n) p) 0) ∧
    ∀ᶠ n in atTop, HighRawStage c S.blocks.a b ℓ (j n) (L n) (scale (i n))
      (f n) (highRawBudget c S.blocks.a b ℓ (j n)) := by
  have hRadius := high_near_radius_top hL hNear
  refine ⟨high_stage_price windows hRate hL hRadius (hNear.mono fun _ h => h.band.2), ?_⟩
  filter_upwards [high_raw_selected_valid S trial hL hNear, hL.eventually_ge_atTop 1, hNear, hCurve]
    with n hStage hn hScale hF
  obtain ⟨hj, hb, hbj, hℓ, hr⟩ := hStage
  obtain ⟨hf, hWeight, hCont, hE, hEnergy⟩ := hF
  let j := S.design.windows.stage (scale (i n))
  have valid : 0 < S.blocks.a ∧ validStage (fun k => (b k : ℝ)) ℓ j :=
    ⟨S.fit.region.a_pos, hj, hb, hbj, hℓ⟩
  rw [highRawBudget, dite_eq_left valid]
  exact (high_raw_stage c valid.1 b ℓ j hj hb hbj hℓ).choose_spec.2
    hn hr hScale.reciprocal hScale.upper hf hWeight hCont hE hEnergy

end QG.Scalar.Fields
