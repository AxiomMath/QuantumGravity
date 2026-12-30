import QG.Scalar.BlackHoles.Barriers.Apertures.ThermalPointwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Pointwise power and entropy bounds on the high-frequency tail. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH

namespace QG.Scalar.Barriers

theorem exp_high_cutoff_lt :
    Real.exp (-(75 / 2 : ℝ)) < 1 / 17000000000000000 := by
  have h1 : (1359 / 500 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    convert Real.add_one_le_exp (1 / 2) using 1
    norm_num
  have hp : (1359 / 500 : ℝ) ^ 37 * (3 / 2) ≤ Real.exp (75 / 2) := by
    rw [show (75 / 2 : ℝ) = (37 : ℕ) * (1 : ℝ) + 1 / 2 by norm_num, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 37) hhalf (by norm_num) (by positivity)
  have he : (17000000000000000 : ℝ) < Real.exp (75 / 2) := lt_of_lt_of_le (by norm_num) hp
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) he

private theorem boltzmann_high {z : ℝ} (hz : 3 / 2 ≤ z) :
    Real.exp (-25 * z) < 1 / 17000000000000000 :=
  lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_high_cutoff_lt

private theorem thermal_compare (F : Barrier) (i : ModeIndex) {z : ℝ} (hz : 3 / 2 ≤ z) :
    occupation F i z ≤ Real.exp (-25 * z) / (1 - Real.exp (-25 * z)) := by
  have hz0 : 0 < z := by linarith
  have hden : 0 < Real.exp (25 * z) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hden' : 0 < 1 - Real.exp (-25 * z) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hle : Real.exp (25 * z) - 1 ≤ Real.exp (8 * Real.pi * z) - 1 := by
    gcongr
    nlinarith [Real.pi_gt_d2]
  have hocc : occupation F i z ≤ thermal z := by
    unfold occupation
    exact mul_le_of_le_one_left (thermal_pos hz0).le (transmission_bounds F i.high hz0).2
  refine hocc.trans ((inv_anti₀ hden hle).trans_eq ?_)
  rw [show -25 * z = -(25 * z) by ring, Real.exp_neg]
  field_simp

private theorem planck_high_le {z : ℝ} (hz : 3 / 2 ≤ z) :
    Real.exp (-25 * z) / (1 - Real.exp (-25 * z)) ≤ (101 / 100) * Real.exp (-25 * z) := by
  have he := boltzmann_high hz
  have hd : (100 / 101 : ℝ) ≤ 1 - Real.exp (-25 * z) := by linarith
  exact (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) hd).trans_eq (by ring)

/-- The Gibbs upper bound for the boson entropy at a positive occupation. -/
theorem boson_gibbs_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    boson r ≤ a * r + Real.exp (-a) / (1 - Real.exp (-a)) := by
  let q := Real.exp (-a)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : 0 < 1 - q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hp : 0 < 1 + r := by positivity
  have h1 := Real.log_le_sub_one_of_pos (mul_pos hq1 hp)
  have h2 := Real.log_le_sub_one_of_pos (mul_pos hq (div_pos hp hr))
  rw [Real.log_mul hq1.ne' hp.ne'] at h1
  rw [Real.log_mul hq.ne' (div_pos hp hr).ne', Real.log_div hp.ne' hr.ne',
    show Real.log q = -a from Real.log_exp _] at h2
  have hs := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hr.le)
  have hzero : (1 - q) * (1 + r) - 1 + r * (q * ((1 + r) / r) - 1) = 0 := by
    field_simp
    ring
  rw [hzero] at hs
  have hb : boson r ≤ a * r - Real.log (1 - q) := by unfold boson; linarith
  have hlog : -Real.log (1 - q) ≤ q / (1 - q) := by
    rw [← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hq1)).trans_eq ?_
    field_simp
    ring
  exact hb.trans (by linarith)

theorem high_power_integrand_le (F : Barrier) (i : ModeIndex) {z : ℝ} (hz : 3 / 2 ≤ z) :
    z * occupation F i z / (2 * Real.pi) ≤ (17 / 100) * z * Real.exp (-25 * z) := by
  have hz0 : 0 ≤ z := by linarith
  have hnorm : (101 / 100 : ℝ) / (2 * Real.pi) ≤ 17 / 100 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_gt_three]
  calc
    _ ≤ z * ((101 / 100) * Real.exp (-25 * z)) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((thermal_compare F i hz).trans (planck_high_le hz)) hz0)
        (by positivity)
    _ = ((101 / 100) / (2 * Real.pi)) * (z * Real.exp (-25 * z)) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hnorm (by positivity)

theorem high_entropy_integrand_le (F : Barrier) (i : ModeIndex) {z : ℝ} (hz : 3 / 2 ≤ z) :
    boson (occupation F i z) / (2 * Real.pi) ≤ (221 / 50) * z * Real.exp (-25 * z) := by
  have hz0 : 0 < z := by linarith
  have hnorm : (101 / 100 : ℝ) / (2 * Real.pi) ≤ 17 / 100 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_gt_three]
  let q := Real.exp (-25 * z)
  have hocc := (thermal_compare F i hz).trans (planck_high_le hz)
  have hplanck := planck_high_le hz
  have hg := boson_gibbs_le (show 0 < 25 * z by positivity) (occupation_pos F i hz0)
  rw [show -(25 * z) = -25 * z by ring] at hg
  have hb : boson (occupation F i z) ≤ ((101 / 100) * q) * (26 * z) := calc
    _ ≤ (25 * z) * ((101 / 100) * q) + (101 / 100) * q :=
      hg.trans (add_le_add (mul_le_mul_of_nonneg_left hocc (by positivity)) hplanck)
    _ = ((101 / 100) * q) * (25 * z + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by dsimp [q]; positivity)
  calc
    _ ≤ ((101 / 100) * q) * (26 * z) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = ((101 / 100) / (2 * Real.pi)) * (q * (26 * z)) := by ring
    _ ≤ (17 / 100) * (q * (26 * z)) := mul_le_mul_of_nonneg_right hnorm (by dsimp [q]; positivity)
    _ = _ := by dsimp [q]; ring

end QG.Scalar.Barriers
