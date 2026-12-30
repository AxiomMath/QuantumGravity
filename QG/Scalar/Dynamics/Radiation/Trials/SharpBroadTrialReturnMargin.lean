import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialRay
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadRotatedStrict
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialMargin
import QG.Scalar.Dynamics.Radiation.Counting.FittedReturn
import QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalEndpoint

/-! A nonzero fitted return supplies the margin at the closing endpoint. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Witness QG.Approximation Canonical Einstein
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)

set_option autoImplicit false

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    (hG : BroadTrialEstimate S trial)

include windows hRate hW hG in
/-- The fitted return has size quadratic in the incident strength. Its nonzero
normalized limit gives the strict cone defect required on the live collar. -/
theorem broad_trial_return_margin {Y : Realized c} {e : Canonical.Background Y}
    {s : History} {r : Amp} {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hw : Canonical.ReturnWave e s r)
    (hFit : FittedReturn e s b (fun n => toEnergy c (x n)))
    (hne : ¬ r =ᵐ[volume] 0) :
    ∀ᶠ n in atTop, let y := toEnergy c (x n)
      ‖L n • flux y‖ + 2*(L n)^(9/10:ℝ) ≤ L n*xNorm 0 y^2 +
        L n * (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c y) (L n) i) := by
  let β (n : ℕ) := (b n)^2
  let y (n : ℕ) := toEnergy c (x n)
  let d (n : ℕ) := L n * xNorm 0 (y n)^2
  have hb := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  have hβ : Tendsto β atTop (𝓝 0) := by
    simpa only [β, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hb.pow 2
  have hβne : ∀ᶠ n in atTop, β n ≠ 0 :=
    (hs.2.eventually self_mem_nhdsWithin).mono fun _ hn => pow_ne_zero 2 hn
  have hDef : ∃ η > (0 : ℝ), ∀ᶠ n in atTop,
      η * (β n)^2 ≤ xNorm 0 (y n)^2 - ‖flux (y n)‖ :=
    broad_strict_tail hβne (fun n => (amplitude_norm_of_order (hFit.1 n 0)).1)
      (amplitude_norm_of_order (hw.2.1 0)).1
      (broad_energy_nonzero c hne) (hFit.energy hw hs.2).2
  have hSize : ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm m (y n) ≤ C * |β n| := by
    intro m
    obtain ⟨C, hC, hSize⟩ := hFit.closing_size hw hb m
    refine ⟨C, hC, hSize.mono fun n hn => ?_⟩
    simpa only [β, abs_of_nonneg (sq_nonneg (b n))] using hn
  have hBand : ∀ᶠ n in atTop, L n^(99/100 : ℝ) ≤ d n ∧
      HighLive (c.mass * S.blocks.a) (d n) (B n) ∧
      L n * xNorm 0 (y n)^2 ∈ Icc (31/32 * d n) (33/32 * d n) := by
    filter_upwards [hFloor, hLive, hs.1.eventually_gt_atTop 0] with n hFloor hLive hl
    have hd : 0 < d n := (Real.rpow_pos_of_pos hl _).trans_le hFloor.2
    change _ ∧ _ ∧ d n ∈ Icc _ _
    exact ⟨hFloor.2, hLive, by linarith, by linarith⟩
  exact broad_trial_margin S trial hG hs.1 hβ hx.input.valid hx.input.weighted
    hSize hDef hBand (broad_trial_all S trial windows hRate hW hs hx)

end QG.Scalar.Dynamics.Radiation
