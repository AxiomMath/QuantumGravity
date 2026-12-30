import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialEnergy
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialZero
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadTrialScaled

/-! At small clock energy the entire fitted perturbation vanishes locally. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

open Canonical.CellRegion (scale)
open QG.Scalar.Geometry (x_add x_smul)
open private trialLength_pos from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

/-- A nonzero mass collar with energy at most one has radius at most
L⁵. Every activation there vanishes below a fixed first-order budget,
uniformly over those radii and independently of the carrier. -/
theorem broad_trial_low_free :
    ∃ ε > (0:ℝ), ∀ᶠ l : ℝ in atTop, ∀ y : Amp, X 1 y → xNorm 0 y ^ 2 ≤ 1 →
      xNorm 1 y ^ 2 * (1 + (S.design.windows.stage (l^5) : ℝ)) ≤ ε →
      broadTrialEnergy S trial l y = normAmp y^2 := by
  let α := 9/16 * (c.mass*S.blocks.a)
  let K := 2*c.length / c.mass
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hα : 0 < α := mul_pos (by norm_num) trial.bounds.scale_pos
  have hK : 0 < K := div_pos (mul_pos (by norm_num) trialLength_pos) hm
  refine ⟨(S.blocks.a/8)/K,div_pos (div_pos S.blocks.a_pos (by norm_num)) hK,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop α⁻¹] with l hl hlα
  have hpos := zero_lt_one.trans_le hl
  intro y hy h₀ h₁
  have zero (i : ℕ) : newtonSignedValue S.design trial.stages (toAmp c y) l i = 0 := by
    by_cases hi : l*xNorm 0 y^2 ≤ α*scale i
    · exact high_mass_miss_value S.design trial.stages l hpos.le y i (.inl hi)
    have hScale : scale i ≤ l^5 := by
      apply le_of_mul_le_mul_left _ hα
      calc
        _ ≤ l*xNorm 0 y^2 := le_of_not_ge hi
        _ ≤ l := mul_le_of_le_one_right hpos.le h₀
        _ = (α*α⁻¹)*l := by rw [mul_inv_cancel₀ hα.ne',one_mul]
        _ ≤ (α*l)*l := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlα hα.le) hpos.le
        _ ≤ α*l^5 := by
          rw [mul_assoc, ← pow_two]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ 5)) hα.le
    have hj : (S.design.windows.stage (scale i):ℝ) ≤
        1 + (S.design.windows.stage (l^5):ℝ) :=
      (Nat.cast_le.mpr (S.design.windows.increasing hScale)).trans
        (le_add_of_nonneg_left zero_le_one)
    apply broad_trial_zero S.design trial.stages hpos hy i
    calc
      _ = xNorm 1 y^2 * (S.design.windows.stage (scale i) : ℝ) * K := by
        dsimp only [K]
        ring
      _ ≤ xNorm 1 y^2 * (1 + (S.design.windows.stage (l^5):ℝ)) * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (sq_nonneg _)) hK.le
      _ ≤ _ := (le_div_iff₀ hK).mp h₁
  simp only [broadTrialEnergy, zero, tsum_zero, add_zero]

/-- The signed energy agrees with the free one in a neighbourhood
on every smooth affine line through a low incident label. -/
theorem broad_trial_low_line {L : ℕ → ℝ} {x : ℕ → Amp} (hL : Tendsto L atTop atTop)
    (hx : ∀ n, SmoothEnergy (toEnergy c (x n)))
    (h : BroadLowClock c S.design.windows L x) :
    ∀ᶠ n in atTop, ∀ v : Amp, SmoothEnergy v →
      (fun r : ℝ => broadTrialEnergy S trial (L n) (toEnergy c (x n) + r • v)) =ᶠ[𝓝 0]
        (fun r => normAmp (toEnergy c (x n) + r • v)^2) := by
  obtain ⟨ε,hε,hFree⟩ := broad_trial_low_free S trial
  filter_upwards [hL.eventually hFree,broad_trial_low_near h hx ε hε] with n hn he v hv
  filter_upwards [he v hv] with r hr
  exact hn _ (x_add (hx n 1) (x_smul r (hv 1))) hr.1 hr.2

end QG.Scalar.Dynamics.Radiation
