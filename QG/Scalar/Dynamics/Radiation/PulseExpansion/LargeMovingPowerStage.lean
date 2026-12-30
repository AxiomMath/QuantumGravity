import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerCentre
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardJoin

/-! Logarithmic radial stages on the power-small centres. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Canonical Fields

set_option autoImplicit false

variable {c : Constants}

/-- Every fixed positive power of label smallness pays the logarithmic stage. -/
theorem MovingPowerCentre.stage {W : RadialDelay.Windows} {M : ℕ → ℝ} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {y}, MovingPowerCentre c L M δ y →
      xNorm 1 y ^ 2 * (1+(W.stage (L^5) : ℝ)) ≤ ε := by
  have hPow : Tendsto (fun L : ℝ => L^5) atTop atTop := tendsto_pow_atTop (by decide)
  let C := 2+Real.log 2
  filter_upwards [eventually_ge_atTop (1:ℝ), hPow.eventually W.slow,
    (isLittleO_log_rpow_atTop hδ).bound (show 0 < ε/10 by positivity),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (2*C/ε)]
    with L hL hStage hLog hAbsorb
  intro y hy
  have hL₀ := zero_lt_one.trans_le hL
  have hp : 0 < L^δ := Real.rpow_pos_of_pos hL₀ δ
  have hLogL : Real.log L ≤ ε/10 * L^δ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_pos hp] using hLog)
  have hLogBound : Real.log (1+L^5) ≤ Real.log 2 + 5*Real.log L := by
    have h := Real.log_le_log (by positivity : 0 < 1+L^5)
      (show 1+L^5 ≤ 2*L^5 by linarith [one_le_pow₀ (n := 5) hL])
    rwa [Real.log_mul (by norm_num) (pow_pos hL₀ _).ne', Real.log_pow, Nat.cast_ofNat] at h
  have hC : 2*C ≤ L^δ * ε := (div_le_iff₀ hε).mp hAbsorb
  have hDen : 1+(W.stage (L^5):ℝ) ≤ ε*L^δ := by
    dsimp only [C] at hC
    linarith only [hStage, hLogBound, hLogL, hC]
  have hSmall : xNorm 1 y ^ 2 ≤ L^(-δ) := calc
    _ ≤ (L^(-δ))^2 := pow_le_pow_left₀ (Geometry.xNorm_nonneg 1 y) hy.small 2
    _ ≤ 1 * L^(-δ) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr hδ.le)) (by positivity)
    _ = _ := one_mul _
  calc
    _ ≤ L^(-δ)*(ε*L^δ) := mul_le_mul hSmall hDen (by positivity) (by positivity)
    _ = ε := by
      rw [mul_left_comm, ← Real.rpow_add hL₀, neg_add_cancel, Real.rpow_zero, mul_one]

end QG.Scalar.Dynamics.Radiation
