import QG.Scalar.Integration.Operations.DyadicClockMesh
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Dyadic weights from the occupied slow count cap and lower energy cutoff. -/

noncomputable section

open Filter

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel.BH
open private radialDyad_pos radialDyad_one_le radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false

/-- The slow count ratio with an arbitrary fixed logarithmic power. -/
def slowWeight (n j : ℕ) : ℝ :=
  (1 + Real.log (r j)) ^ n *
    (Real.exp (-Real.sqrt (Real.log (r j))) + r j ^ (-1 + 1 / 512 : ℝ))

private theorem log_dyad_tendsto : Tendsto (fun j => Real.log (r j)) atTop atTop :=
  Real.tendsto_log_atTop.comp radialDyad_tendsto

private theorem exp_sqrt_le_inverse_power (q : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-Real.sqrt x) ≤ x ^ (-q) := by
  have h := Real.tendsto_sqrt_atTop.eventually
    (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-(2 * q))).eventuallyLE
  filter_upwards [eventually_ge_atTop (0 : ℝ), h] with x hx h
  change ‖Real.exp (-(1 : ℝ) * Real.sqrt x)‖ ≤ ‖(Real.sqrt x) ^ (-(2 * q))‖ at h
  rw [neg_one_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)] at h
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx,
    show (1 / 2 : ℝ) * -(2 * q) = -q by ring] at h
  simpa only [Real.sqrt_eq_rpow] using h

private theorem summable_log_inverse_square :
    Summable (fun j : ℕ => Real.log (r j) ^ (-2 : ℝ)) := by
  have hs := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
  simpa only [r, Real.log_pow, Real.mul_rpow (Nat.cast_nonneg _)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))] using hs.mul_right (Real.log 2 ^ (-2 : ℝ))

/-- Every fixed logarithmic power is summable against the two slow decay terms. -/
theorem slowWeight_summable (n : ℕ) : Summable (slowWeight n) := by
  let b : ℝ := 1 - 1 / 512
  have hb : 0 < b := by norm_num [b]
  let q : ℝ := (n : ℝ) + 2
  have hp := (isLittleO_log_rpow_rpow_atTop q hb).eventuallyLE
  apply Summable.of_norm_bounded_eventually_nat
    (summable_log_inverse_square.mul_left ((2 : ℝ) ^ n * 2))
  filter_upwards [log_dyad_tendsto.eventually_ge_atTop 1,
    log_dyad_tendsto.eventually (exp_sqrt_le_inverse_power q), radialDyad_tendsto.eventually hp]
    with j hj he hp
  let L := Real.log (r j)
  have hL : 0 < L := zero_lt_one.trans_le hj
  have hr := radialDyad_pos j
  change ‖L ^ q‖ ≤ ‖r j ^ b‖ at hp
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at hp
  have hd : r j ^ (-1 + 1 / 512 : ℝ) ≤ L ^ (-q) := by
    rw [show (-1 + 1 / 512 : ℝ) = -b by ring, Real.rpow_neg hr.le, Real.rpow_neg hL.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hr b) (Real.rpow_pos_of_pos hL q)).2 hp
  change ‖(1 + L) ^ n * (Real.exp (-Real.sqrt L) + r j ^ (-1 + 1 / 512 : ℝ))‖ ≤
    ((2 : ℝ) ^ n * 2) * L ^ (-2 : ℝ)
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * L) ^ n * (L ^ (-q) + L ^ (-q)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [hj]) n) (add_le_add he hd)
        (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ n * 2) * (L ^ n * L ^ (-q)) := by rw [mul_pow]; ring
    _ = _ := by
      rw [← Real.rpow_natCast L n, ← Real.rpow_add hL, show (n : ℝ) + -q = -2 by ring]

/-- The slow count cap converts the two leading powers into a linear count bound. -/
theorem slowWeight_count_bound (j : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hcap : M ≤ (r j) ^ 2 * Real.exp (-2 * Real.sqrt (Real.log (r j)))) :
    (r j)⁻¹ * (M ^ (3 / 2 : ℝ) + r j ^ (1 / 512 : ℝ) * M) ≤
      (Real.exp (-Real.sqrt (Real.log (r j))) + r j ^ (-1 + 1 / 512 : ℝ)) * M := by
  have hr := radialDyad_pos j
  let x := Real.sqrt (Real.log (r j))
  have hroot : Real.sqrt M ≤ r j * Real.exp (-x) := by
    have h := Real.sqrt_le_sqrt hcap
    change Real.sqrt M ≤ Real.sqrt (r j ^ 2 * Real.exp (-2 * x)) at h
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le,
      show -2 * x = -x + -x by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg _)] at h
  have hpow : M ^ (3 / 2 : ℝ) = Real.sqrt M * M := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul_natCast hM, ← Real.sqrt_eq_rpow, pow_succ, Real.sq_sqrt hM, mul_comm]
  have hscaled : (r j)⁻¹ * Real.sqrt M ≤ Real.exp (-x) := calc
    _ ≤ (r j)⁻¹ * (r j * Real.exp (-x)) := mul_le_mul_of_nonneg_left hroot (inv_nonneg.mpr hr.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hsmall : (r j)⁻¹ * r j ^ (1 / 512 : ℝ) = r j ^ (-1 + 1 / 512 : ℝ) := by
    rw [Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_one]
  rw [hpow, mul_add, ← mul_assoc, ← mul_assoc, ← add_mul, hsmall]
  exact mul_le_mul_of_nonneg_right (add_le_add hscaled le_rfl) hM

/-- At large dyads the prescribed lower energy cutoff bounds the fixed power floor. -/
theorem slowWeight_energy_onset :
    ∀ᶠ j : ℕ in atTop,
      r j ^ (31 / 32 : ℝ) ≤ r j * Real.exp (-(Real.log (r j) ^ (5 / 8 : ℝ))) := by
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
    log_dyad_tendsto).eventually_ge_atTop 32
  filter_upwards [hlarge, log_dyad_tendsto.eventually_ge_atTop 1] with j hj hl
  have hL : 0 < Real.log (r j) := zero_lt_one.trans_le hl
  have hmul := mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hL.le (5 / 8 : ℝ))
  change 32 * Real.log (r j) ^ (5 / 8 : ℝ) ≤
    Real.log (r j) ^ (3 / 8 : ℝ) * Real.log (r j) ^ (5 / 8 : ℝ) at hmul
  rw [← Real.rpow_add hL, show (3 / 8 : ℝ) + 5 / 8 = 1 by norm_num, Real.rpow_one] at hmul
  calc
    _ = Real.exp (Real.log (r j) * (31 / 32 : ℝ)) := Real.rpow_def_of_pos (radialDyad_pos j) _
    _ ≤ Real.exp (Real.log (r j) + -(Real.log (r j) ^ (5 / 8 : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith only [hmul])
    _ = _ := by rw [Real.exp_add, Real.exp_log (radialDyad_pos j)]


end QG.Scalar.Integration.RegisteredSplitting
