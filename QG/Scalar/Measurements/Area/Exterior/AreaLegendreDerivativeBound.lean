import QG.Scalar.Measurements.Area.Exterior.AreaLegendreEquation
import QG.Scalar.Measurements.Area.Exterior.AreaZonalDerivativeEnergy
import Mathlib.Data.Nat.Choose.Bounds

/-! Polynomial derivative budgets for every angular degree. -/

noncomputable section
open QG.ScalarModel.BH Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private legendre_smooth legendre_deriv_eq_zero
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencySeedFinite

private theorem areaLegendre_endpoint_bound (l j : ℕ) (hj : j ≤ l) {a : ℝ} (ha : a^2 = 1) :
    |iteratedDeriv j (legendre l) a| ≤ ((l : ℝ)+1)^(2*j) := by
  have ha₁ : |a| = 1 := by
    have h := congrArg abs ha
    rw [abs_pow, abs_one] at h
    nlinarith [abs_nonneg a]
  rw [QG.Scalar.Barriers.trialWave_legendre_endpoint_deriv l j ha, abs_div, abs_mul, abs_mul,
    abs_pow, ha₁, one_pow, mul_one, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^j),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((l+j).choose l : ℝ)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l.descFactorial j : ℝ))]
  have hC : ((l+j).choose l : ℝ) ≤ ((l : ℝ)+j)^j := by
    have hchoose : (l+j).choose l = (l+j).choose j := by
      rw [← Nat.choose_symm (n := l+j) (k := l) (by omega), Nat.add_sub_cancel_left]
    rw [hchoose]
    exact_mod_cast Nat.choose_le_pow (l+j) j
  have hF : (l.descFactorial j : ℝ) ≤ (l : ℝ)^j := by exact_mod_cast Nat.descFactorial_le_pow l j
  have hlj : (j : ℝ) ≤ l := by exact_mod_cast hj
  calc
    _ ≤ (((l : ℝ)+j)^j * (l : ℝ)^j) / 2^j :=
      div_le_div_of_nonneg_right (mul_le_mul hC hF (by positivity) (by positivity)) (by positivity)
    _ = ((((l : ℝ)+j) / 2) * l)^j := by rw [mul_pow, div_pow, mul_div_right_comm]
    _ ≤ ((l : ℝ)+1)^(2*j) := by
      rw [pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ (l : ℝ) by positivity) (sub_nonneg.mpr hlj)]

/-- On the original angular interval, the bound is uniform through
the full multiplicity at degree l. The exponent is exactly 2j. -/
theorem areaLegendre_iteratedDeriv_bound (l j : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |iteratedDeriv j (legendre l) t| ≤ ((l : ℝ)+1)^(2*j) := by
  have hSmooth (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k (legendre l)) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using legendre_smooth l
    | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv' (n := ∞)
  by_cases hj : j < l
  · have hj' : (j : ℝ) < l := by exact_mod_cast hj
    have hlam : (0 : ℝ) < (l : ℝ)*((l : ℝ)+1) - (j : ℝ)*((j : ℝ)+1) := by
      rw [show (l : ℝ)*((l : ℝ)+1) - (j : ℝ)*((j : ℝ)+1) =
        ((l : ℝ)-j)*((l : ℝ)+j+1) by ring]
      exact mul_pos (sub_pos.mpr hj') (by positivity)
    refine (areaZonalEnergy_endpoint ((hSmooth j).of_le (by simp))
      (show 1 ≤ (2:ℝ)*((j : ℝ)+1) by linarith [Nat.cast_nonneg (α := ℝ) j])
      hlam (fun x _ => ?_) ht).trans ?_
    · simpa only [iteratedDeriv_succ] using areaLegendre_iteratedEquation l j x
    · exact max_le (areaLegendre_endpoint_bound l j hj.le (by norm_num))
        (areaLegendre_endpoint_bound l j hj.le (by norm_num))
  · rcases eq_or_lt_of_le (Nat.le_of_not_gt hj) with rfl | hlt
    · have h := is_const_of_deriv_eq_zero ((hSmooth l).differentiable (by simp))
        (fun t => by rw [← iteratedDeriv_succ, legendre_deriv_eq_zero]; rfl) t 1
      rw [h]
      exact areaLegendre_endpoint_bound l l le_rfl (by norm_num)
    · have h : iteratedDeriv j (legendre l) = 0 := by
        have hSplit : iteratedDeriv j (legendre l) =
            iteratedDeriv (j-(l+1)) (iteratedDeriv (l+1) (legendre l)) := by
          simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
          rw [Nat.sub_add_cancel (by omega)]
        rw [hSplit, legendre_deriv_eq_zero]
        exact funext fun _ => iteratedDeriv_const_zero
      rw [h]
      simpa only [Pi.zero_apply, abs_zero] using
        (pow_nonneg (by positivity : 0 ≤ (l : ℝ)+1) (2*j))

end QG.Scalar.Laboratory
