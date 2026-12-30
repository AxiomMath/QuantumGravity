import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput

/-! Uniform energy bounds on the thin interval from weighted middle data. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Einstein
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open QG.Scalar.Laboratory (newton_energy_label)

set_option autoImplicit false

private theorem broad_thin_input_bound {c : Constants} {b : ℕ → ℝ} {x : ℕ → Amp}
    (hx : MiddleInput (fun n => |b n|) x) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm m (toEnergy c (x n)) ≤ K * |b n| := by
  obtain ⟨D, hD, hSize⟩ := hx.size (m + 1)
  refine ⟨Real.sqrt c.hbar * D, mul_nonneg (Real.sqrt_nonneg _) hD, ?_⟩
  filter_upwards [hSize] with n hn
  calc
    _ ≤ Real.sqrt c.hbar * normAmp (weightAmp (labelWeight (m + 1)) (x n)) :=
      (newton_energy_label c m (hx.valid n) (hx.weighted n (m + 1))).2
    _ ≤ Real.sqrt c.hbar * (D * |b n|) := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

theorem broad_thin_growth {c : Constants} {b : ℕ → ℝ} {x : ℕ → Amp} {y : ℕ → ℝ → Amp}
    {T : ℝ} (hx : MiddleInput (fun n => |b n|) x) (hb : Tendsto b atTop (𝓝 0))
    (hy : ∀ᶠ n in atTop, ∀ s, |s| ≤ T → SmoothEnergy (y n s))
    (h : ∀ m, 6 ≤ m → ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T →
      xNorm m (y n s) ≤ C * xNorm m (toEnergy c (x n))) :
    (∀ m, ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → xNorm m (y n s) ≤ K * |b n|) ∧
    ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ s, |s| ≤ T → xNorm 2 (y n s) ≤ r := by
  have hGrowth (m : ℕ) :
      ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → xNorm m (y n s) ≤ K * |b n| := by
    obtain ⟨C, hC, hPropagate⟩ := h (max m 6) (le_max_right m 6)
    obtain ⟨K, hK, hInput⟩ := broad_thin_input_bound (c := c) hx (max m 6)
    refine ⟨C * K, mul_nonneg hC hK, ?_⟩
    filter_upwards [hy, hPropagate, hInput] with n hyₙ hPropagateₙ hInputₙ
    intro s hs
    calc
      _ ≤ xNorm (max m 6) (y n s) := (lower_X (le_max_left m 6) (hyₙ s hs (max m 6))).2
      _ ≤ C * xNorm (max m 6) (toEnergy c (x n)) := hPropagateₙ s hs
      _ ≤ C * (K * |b n|) := mul_le_mul_of_nonneg_left hInputₙ hC
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨hGrowth, ?_⟩
  intro r hr
  obtain ⟨K, _, hSecond⟩ := hGrowth 2
  have hLimit : Tendsto (fun n => K * |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using hb.abs.const_mul K
  filter_upwards [hSecond, hLimit.eventually_le_const hr] with n hn hSmall
  exact fun s hs => (hn s hs).trans hSmall

theorem broad_thin_quadratic {c : Constants} {b : ℕ → ℝ} {x : ℕ → Amp}
    (hx : MiddleInput (fun n => |b n|) x) (hb : Tendsto b atTop (𝓝 0)) (m : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ᶠ n in atTop, xNorm m (toEnergy c (x n))^2 ≤ D * |b n| := by
  obtain ⟨K, _, hInput⟩ := broad_thin_input_bound (c := c) hx m
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hb.abs
  refine ⟨K ^ 2, sq_nonneg _, ?_⟩
  filter_upwards [hInput, hAbs.eventually_le_const zero_lt_one] with n hn hSmall
  have hSquare : |b n| ^ 2 ≤ |b n| := by
    rw [pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) hSmall
  calc
    _ ≤ (K * |b n|) ^ 2 := pow_le_pow_left₀ (xNorm_nonneg _ _) hn 2
    _ = K ^ 2 * |b n| ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hSquare (sq_nonneg _)

end QG.Scalar.Dynamics.Radiation
