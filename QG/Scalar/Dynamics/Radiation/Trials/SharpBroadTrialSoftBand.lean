import QG.Scalar.Fields.Newton.Evolution.HighLiveCurve
import QG.Scalar.Fields.Newton.Activation.HighSignedRate

/-! Uniform soft-band room at the stages of the live trial list. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open private high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve
open private high_signed_scalar_bounds from QG.Scalar.Fields.Newton.Activation.HighSignedRate
open private high_stage_base from QG.Scalar.Fields.Newton.Spin.HighStagePrice

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)

include trial windows hRate hW in
/-- The installed price pays the lower-edge cutoff at every live stage. -/
theorem broad_trial_soft_band {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n)) :
    ∀ᶠ n in atTop, ∀ i ∈ B n,
      let j := S.design.windows.stage (scale i)
      1 ≤ ℓ j ∧ scale i / L n * c.length * (L n)^(-1/16:ℝ) < Real.exp (-(j:ℝ)^4) := by
  let a := c.mass * S.blocks.a
  have ha : 0 < a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) S.blocks.a_pos
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let C := 8 / a * c.length
  have hC : 0 < C := mul_pos (div_pos (by norm_num) ha) hLength
  obtain ⟨j₀, hStage⟩ := eventually_atTop.mp
    (hRate.and ((trial.width.eventually_ge_atTop 1).and (eventually_ge_atTop (3 : ℕ))))
  have hNear := hs.1.eventually
    (high_near_rate windows hW ha zero_lt_one 0 j₀ 1 (ξ := (1/32 : ℝ)) (by norm_num))
  have hb := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  have hSmall := (high_live_energy_tendsto c hx.input hb 0).eventually_le_const zero_lt_one
  have hGrow := hs.1.eventually
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)).eventually_gt_atTop C)
  filter_upwards [hs.1.eventually_gt_atTop 0, hFloor, hLive, hNear, hSmall, hGrow]
    with n hL hFloor hLive hNear hSmall hGrow
  intro i hi j
  let e := xNorm 0 (toEnergy c (x n))^2
  let d := L n * e
  have hd : 0 < d := (Real.rpow_pos_of_pos hL _).trans_le hFloor.2
  have hCollar : d ∈ Icc (31/32*d) (33/32*d) := ⟨by linarith, by linarith⟩
  have hMove := (hLive.move hd hCollar).1 i hi
  have he : e ≤ 2 :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSmall 2).trans (by norm_num : (1 : ℝ)^2 ≤ 2)
  have hShare : (1 : ℝ) * (broadShareStage S.design.windows (L n))^(-6 : ℝ) ≤ e := by
    rw [one_mul]
    exact hFloor.1.le
  have hClock : L n^(99/100 : ℝ)/4 ≤ d :=
    (div_le_self (Real.rpow_nonneg hL.le _) (by norm_num : (1 : ℝ) ≤ 4)).trans hFloor.2
  obtain ⟨_, hj, _, hExp⟩ := hNear e he hShare hClock i
    (by change d/4 ≤ a * scale i; linarith only [hMove.1, hd])
    (by change a * scale i ≤ 4*d; linarith only [hMove.2, hd])
  obtain ⟨hRateJ, hWidth, hjThree⟩ := hStage j hj
  refine ⟨hWidth, ?_⟩
  let P := highSignedScalarCost C₀ S.blocks.a bits
  let H := 2 + |old j| + ∑ p ∈ Finset.range (j+1), |P j p|
  obtain ⟨hOne, _, hBase⟩ := high_stage_base old P j
  have hCost : (j : ℝ) + 1 ≤ P j 0 :=
    (high_signed_scalar_bounds C₀ S.blocks.a bits j 0).2.2.2.2.1
  have hjBase : (j : ℝ) ≤ H :=
    (le_add_of_nonneg_right zero_le_one).trans
      (hCost.trans ((le_abs_self _).trans (hBase 0 (Nat.zero_le j))))
  have hPowers : (j : ℝ)^4 ≤ |rate j| := calc
    _ ≤ H^4 := pow_le_pow_left₀ (Nat.cast_nonneg j) hjBase 4
    _ ≤ H^(j+1) := pow_le_pow_right₀ hOne (by omega)
    _ ≤ _ := high_signed_rate_scalar hRateJ
  have hExp₄ : Real.exp ((j : ℝ)^4) ≤ (L n)^(1/32:ℝ) := by
    refine (Real.exp_le_exp.mpr (hPowers.trans (le_add_of_nonneg_left zero_le_one))).trans ?_
    simpa only [one_mul] using hExp
  have hRatio : scale i / L n ≤ 8/a := by
    apply (div_le_iff₀ hL).mpr
    apply le_of_mul_le_mul_left _ ha
    calc
      a * scale i ≤ 4 * d := by linarith only [hMove.2, hd]
      _ ≤ 4 * (L n * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hL.le) (by norm_num)
      _ = _ := by field_simp; ring
  have hProduct : scale i / L n * c.length * (L n)^(-1/16:ℝ) * Real.exp ((j:ℝ)^4) < 1 := calc
    _ ≤ (C * (L n)^(-1/16:ℝ)) * (L n)^(1/32:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hRatio hLength.le) (Real.rpow_nonneg hL.le _))
        hExp₄ (Real.exp_nonneg _) (mul_nonneg hC.le (Real.rpow_nonneg hL.le _))
    _ = C * (L n)^(-1/32:ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hL]
      norm_num
    _ < 1 := by
      rw [show (-1/32 : ℝ) = -(1/32) by ring, Real.rpow_neg hL.le, ← div_eq_mul_inv,
        div_lt_iff₀ (Real.rpow_pos_of_pos hL _), one_mul]
      exact hGrow
  simpa only [one_div, Real.exp_neg] using (lt_div_iff₀ (Real.exp_pos ((j:ℝ)^4))).mpr hProduct

end QG.Scalar.Dynamics.Radiation
