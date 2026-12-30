import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialLow
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadActiveClock
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadClockFloor

/-! The low-clock criterion is uniform over bounded smooth incident labels. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X x_add x_smul xNorm_add_le xNorm_nonneg xNorm_smul)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

theorem broad_trial_low_uniform (hW : TrialOnsets S.design.windows) :
    ∀ᶠ l : ℝ in atTop, ∀ y : Amp, SmoothEnergy y → xNorm 2 y ≤ 1 →
      (xNorm 0 y^2 ≤ (broadShareStage S.design.windows l)^(-6:ℝ) ∨
        l*xNorm 0 y^2 < l^(99/100:ℝ)) → ∀ v : Amp, SmoothEnergy v →
       (fun r : ℝ => broadTrialEnergy S trial l (y + r • v)) =ᶠ[𝓝 0]
       (fun r => normAmp (y + r • v)^2) := by
  obtain ⟨ε, hε, hFree⟩ := broad_trial_low_free S trial
  let δ : ℝ := min 1 ε
  have hδ : 0 < δ := lt_min zero_lt_one hε
  let clock (l : ℝ) : ℝ := 1 + (S.design.windows.stage (l^5) : ℝ)
  have hClock (l : ℝ) : 1 ≤ clock l := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hBudget : ∀ᶠ l : ℝ in atTop, ∀ y : Amp, SmoothEnergy y → xNorm 2 y ≤ 1 →
      (xNorm 0 y^2 ≤ (broadShareStage S.design.windows l)^(-6:ℝ) ∨
        l*xNorm 0 y^2 < l^(99/100:ℝ)) → xNorm 1 y^2 * clock l < δ := by
    classical
    by_contra hFail
    have hBad (n : ℕ) : ∃ (l : ℝ) (y : Amp), (n : ℝ) ≤ l ∧ SmoothEnergy y ∧
        xNorm 2 y ≤ 1 ∧ (xNorm 0 y^2 ≤ (broadShareStage S.design.windows l)^(-6:ℝ) ∨
          l*xNorm 0 y^2 < l^(99/100:ℝ)) ∧ δ ≤ xNorm 1 y^2 * clock l := by
      obtain ⟨l, hl, hlBad⟩ := frequently_atTop.mp (not_eventually.mp hFail) (n : ℝ)
      push Not at hlBad
      obtain ⟨y, hy⟩ := hlBad
      exact ⟨l, y, hl, hy⟩
    choose L y hL hy hUnit hLow hLarge using hBad
    have hCofinal : Tendsto L atTop atTop := tendsto_atTop_mono hL tendsto_natCast_atTop_atTop
    have hFloor : ∀ᶠ n : ℕ in atTop, δ ^ 2 ≤ xNorm 0 (y n)^2 * (clock (L n))^2 := by
      refine Eventually.of_forall fun n => ?_
      have hInterp := broad_xNorm_one_sq_le (hy n)
      rw [← xNorm_zero_eq_normAmp] at hInterp
      have hNorm := hInterp.trans (mul_le_of_le_one_right (xNorm_nonneg 0 (y n)) (hUnit n))
      rw [← mul_pow]
      exact pow_le_pow_left₀ hδ.le
        ((hLarge n).trans (mul_le_mul_of_nonneg_right hNorm (zero_le_one.trans (hClock _)))) 2
    obtain ⟨n, hn⟩ := (broad_clock_floor hW hCofinal (sq_pos_of_pos hδ) hFloor).exists
    exact (hLow n).elim (not_le_of_gt hn.1) (not_lt_of_ge hn.2)
  filter_upwards [hFree, hBudget] with l hl hSmall y hy hUnit hLow v hv
  let upper (r : ℝ) := (xNorm 1 y + |r| * xNorm 1 v)^2 * clock l
  have hUpper : Continuous upper :=
    ((continuous_const.add (continuous_abs.mul continuous_const)).pow 2).mul continuous_const
  have hAt : upper 0 < δ := by
    simpa only [upper, abs_zero, zero_mul, add_zero] using hSmall y hy hUnit hLow
  filter_upwards [hUpper.continuousAt.eventually_lt continuousAt_const hAt] with r hr
  let z := y + r • v
  have hz : X 1 z := x_add (hy 1) (x_smul r (hv 1))
  have hNorm : xNorm 1 z ≤ xNorm 1 y + |r| * xNorm 1 v := by
    rw [← xNorm_smul r (hv 1)]
    exact xNorm_add_le (hy 1) (x_smul r (hv 1))
  have hBound : xNorm 1 z ^ 2 * clock l ≤ δ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (xNorm_nonneg 1 z) hNorm 2)
      (zero_le_one.trans (hClock l))).trans hr.le
  have hZero : xNorm 0 z ^ 2 ≤ 1 := calc
    _ ≤ xNorm 1 z ^ 2 := pow_le_pow_left₀ (xNorm_nonneg 0 z) (lower_X (Nat.zero_le 1) hz).2 2
    _ ≤ xNorm 1 z ^ 2 * clock l := le_mul_of_one_le_right (sq_nonneg _) (hClock l)
    _ ≤ δ := hBound
    _ ≤ 1 := min_le_left _ _
  exact hl z hz hZero (hBound.trans (min_le_right _ _))

end QG.Scalar.Dynamics.Radiation
