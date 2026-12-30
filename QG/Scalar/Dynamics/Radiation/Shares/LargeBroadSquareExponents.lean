import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSquareShare
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale inequalities for the broad square comparison. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

/-- The inverse-power exponent can be fixed before choosing the interval
threshold. All scale inequalities then hold eventually. -/
theorem broad_square_exponents (c : Constants) (B P : ℝ) :
    ∃ p : ℕ, ∀ D : ℝ, ∀ᶠ l : ℝ in atTop,
      1 ≤ l ∧ B ≤ l^(1/2 : ℝ) ∧ D ≤ l^(1/2 : ℝ) ∧
      l^(1/2 : ℝ) ≤ c.mass*l^(2/3 : ℝ)/8 ∧ 8*l^(201/200 : ℝ) ≤ l^2 ∧
      ∀ d ≥ l^(1/2 : ℝ), (d^p)⁻¹ ≤ l^(-(P+1)) := by
  obtain ⟨p, hp⟩ := exists_nat_ge (2*(P+1))
  refine ⟨p, fun D => ?_⟩
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually_ge_atTop (max B D),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/6)).eventually_ge_atTop (8/c.mass),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 199/200)).eventually_ge_atTop 8]
    with l hl hBD hLower hUpper
  have hl₀ := zero_lt_one.trans_le hl
  refine ⟨hl, (le_max_left B D).trans hBD, (le_max_right B D).trans hBD, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
    calc
      _ = 8 * l^(1/2 : ℝ) := mul_comm ..
      _ ≤ (c.mass * l^(1/6 : ℝ)) * l^(1/2 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (by simpa only [mul_comm] using (div_le_iff₀ hMass).mp hLower)
          (Real.rpow_nonneg hl₀.le _)
      _ = c.mass*l^(2/3 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hl₀]
        norm_num
  · calc
      _ ≤ l^(199/200 : ℝ) * l^(201/200 : ℝ) :=
        mul_le_mul_of_nonneg_right hUpper (Real.rpow_nonneg hl₀.le _)
      _ = _ := by rw [← Real.rpow_add hl₀, ← Real.rpow_natCast l 2]; norm_num
  · intro d hd
    have hRoot := Real.rpow_pos_of_pos hl₀ (1/2 : ℝ)
    calc
      _ ≤ ((l^(1/2 : ℝ))^p)⁻¹ :=
        inv_anti₀ (pow_pos hRoot p) (pow_le_pow_left₀ hRoot.le hd p)
      _ = l^(-((p : ℝ)/2)) := by
        rw [← Real.rpow_mul_natCast hl₀.le, Real.rpow_neg hl₀.le,
          show (1/2 : ℝ)*(p : ℝ) = (p : ℝ)/2 by ring]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hp])

/-- The squared signal times the square root of the opening stage
vanishes under the broad square smallness hypothesis. -/
theorem broad_square_stage_small {W : Windows} {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2*(W.stage ((L n)^5) : ℝ)^(-(23/32) : ℝ)) :
    Tendsto (fun n => (b n)^2 * Real.sqrt (1+(W.stage (L n^5) : ℝ))) atTop (𝓝 0) := by
  have hPow : Tendsto (fun n => L n^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp hL
  apply broad_square_small hL
  filter_upwards [hSmall,(W.unbounded.comp hPow).eventually_ge_atTop 1] with n hn ht
  exact hn.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht) (by norm_num)) zero_le_two)

end QG.Scalar.Dynamics.Radiation
