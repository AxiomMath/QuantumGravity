import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues

/-! The continuous Bose integral in the kinetic ceiling of Volume V. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

private def boseSeriesTerm (n : ℕ) (x : ℝ) : ℝ :=
  (x ^ 2 * Real.exp (-((n + 1 : ℝ) * x))) / (n + 1)

private theorem boseSeriesTerm_integrable (n : ℕ) :
    IntegrableOn (boseSeriesTerm n) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2)
    (b := (n + 1 : ℝ)) (by norm_num) (by norm_num) (by positivity)
  unfold IntegrableOn boseSeriesTerm
  simpa only [Real.rpow_one, Real.rpow_two, neg_mul] using
    h.div_const (n + 1 : ℝ)

private theorem integral_boseSeriesTerm (n : ℕ) :
    (∫ x in Ioi 0, boseSeriesTerm n x) = 2 * (1 / (n + 1 : ℝ) ^ 4) := by
  have hg : Real.Gamma 3 = 2 := by norm_num [Real.Gamma_nat_eq_factorial]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := (n + 1 : ℝ))
    (by norm_num) (by positivity)
  have h₁ : (∫ x : ℝ in Ioi 0, x ^ 2 * Real.exp (-((n + 1 : ℝ) * x))) =
      (1 / (n + 1 : ℝ)) ^ 3 * 2 := by
    norm_num [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two, hg,
      Real.rpow_ofNat] at h ⊢
    exact h
  rw [show boseSeriesTerm n = fun x =>
      (x ^ 2 * Real.exp (-((n + 1 : ℝ) * x))) / (n + 1) by rfl,
    integral_div, h₁]
  rw [one_div_pow]
  field_simp

private theorem boseSeriesTerm_nonneg (n : ℕ) (x : ℝ) : 0 ≤ boseSeriesTerm n x := by
  unfold boseSeriesTerm
  positivity

private theorem boseSeriesTerm_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n => boseSeriesTerm n x) (x ^ 2 * -Real.log (1 - Real.exp (-x))) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := Real.exp (-x))
    (by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  convert h.mul_left (x ^ 2) using 1
  funext n
  unfold boseSeriesTerm
  rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, ← mul_div_assoc]
  congr 3
  ring

private theorem zetaFour_shifted :
    HasSum (fun n : ℕ => 1 / (n + 1 : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4) 1).mpr
    hasSum_zeta_four
  simpa [Finset.sum_range_one] using h

/-- The exact radially weighted Bose integral at unit inverse temperature,
with Lebesgue measure in the radial variable. -/
theorem oneDate_boseIntegral :
    (∫ x : ℝ in Ioi 0, x ^ 2 * -Real.log (1 - Real.exp (-x))) = Real.pi ^ 4 / 45 := by
  have hS : HasSum (fun n => ∫ x in Ioi 0, boseSeriesTerm n x) (Real.pi ^ 4 / 45) := by
    convert zetaFour_shifted.mul_left 2 using 1
    · funext n
      exact integral_boseSeriesTerm n
    · ring
  have hN : Summable fun n => ∫ x in Ioi 0, ‖boseSeriesTerm n x‖ := by
    simpa only [Real.norm_of_nonneg (boseSeriesTerm_nonneg _ _)] using hS.summable
  refine (setIntegral_congr_fun measurableSet_Ioi (fun x hx =>
    (boseSeriesTerm_hasSum hx).tsum_eq.symm)).trans ?_
  exact ((hasSum_integral_of_summable_integral_norm boseSeriesTerm_integrable hN).unique hS)


/-- The kinetic Bose integral scales with the inverse temperature cubed. -/
theorem oneDate_boseIntegral_scaled {β : ℝ} (hβ : 0 < β) :
    (∫ x : ℝ in Ioi 0, x ^ 2 * -Real.log (1 - Real.exp (-(β * x)))) =
      β⁻¹ ^ 3 * (Real.pi ^ 4 / 45) := by
  let F (x : ℝ) := x ^ 2 * -Real.log (1 - Real.exp (-x))
  calc
    _ = ∫ x : ℝ in Ioi 0, β⁻¹ ^ 2 * F (β * x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp [F]
      have hScale : β⁻¹ ^ 2 * (β * x) ^ 2 = x ^ 2 := by
        rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
      rw [← mul_assoc, hScale]
    _ = β⁻¹ ^ 2 * (β⁻¹ * ∫ x : ℝ in Ioi 0, F x) := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi F 0 hβ, mul_zero, smul_eq_mul]
    _ = _ := by
      rw [show (∫ x : ℝ in Ioi 0, F x) = Real.pi ^ 4 / 45 from oneDate_boseIntegral]
      ring


private def boseEnergyTerm (n : ℕ) (x : ℝ) : ℝ :=
  x ^ 3 * Real.exp (-((n + 1 : ℝ) * x))

private theorem boseEnergyTerm_integrable (n : ℕ) :
    IntegrableOn (boseEnergyTerm n) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 3)
    (b := (n + 1 : ℝ)) (by norm_num) (by norm_num) (by positivity)
  unfold IntegrableOn boseEnergyTerm
  unfold IntegrableOn at h
  simpa only [Real.rpow_ofNat, Real.rpow_one, neg_mul] using h

private theorem integral_boseEnergyTerm (n : ℕ) :
    (∫ x in Ioi 0, boseEnergyTerm n x) = 6 * (1 / (n + 1 : ℝ) ^ 4) := by
  have hg : Real.Gamma 4 = 6 := by norm_num [Real.Gamma_nat_eq_factorial]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (r := (n + 1 : ℝ))
    (by norm_num) (by positivity)
  unfold boseEnergyTerm
  norm_num [show (4 : ℝ) - 1 = 3 by norm_num, Real.rpow_ofNat, hg] at h
  rw [h, one_div, mul_comm]

private theorem boseEnergyTerm_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n => boseEnergyTerm n x) (x ^ 3 / (Real.exp x - 1)) := by
  have hχ : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h := (hasSum_geometric_of_lt_one (Real.exp_nonneg (-x)) hχ).mul_left
    (x ^ 3 * Real.exp (-x))
  convert h using 1
  · funext n
    unfold boseEnergyTerm
    rw [mul_assoc, ← pow_succ', ← Real.exp_nat_mul]
    push_cast
    congr 2
    ring
  · have hp := Real.exp_pos x
    have he : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    rw [Real.exp_neg]
    field_simp [ne_of_gt (sub_pos.mpr he)]

/-- The energy integral of the unshifted Bose occupation at inverse
temperature one, with the exact third radial moment. -/
theorem oneDate_boseEnergyIntegral :
    (∫ x : ℝ in Ioi 0, x ^ 3 / (Real.exp x - 1)) = Real.pi ^ 4 / 15 := by
  have hS : HasSum (fun n => ∫ x in Ioi 0, boseEnergyTerm n x) (Real.pi ^ 4 / 15) := by
    convert zetaFour_shifted.mul_left 6 using 1
    · funext n
      exact integral_boseEnergyTerm n
    · ring
  have hNorm (n : ℕ) :
      (∫ x in Ioi 0, ‖boseEnergyTerm n x‖) = ∫ x in Ioi 0, boseEnergyTerm n x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change ‖boseEnergyTerm n x‖ = boseEnergyTerm n x
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hx) _) (Real.exp_nonneg _))
  have hN : Summable fun n => ∫ x in Ioi 0, ‖boseEnergyTerm n x‖ := by
    simp only [hNorm]
    exact hS.summable
  refine (setIntegral_congr_fun measurableSet_Ioi (fun x hx =>
    (boseEnergyTerm_hasSum hx).tsum_eq.symm)).trans ?_
  exact (hasSum_integral_of_summable_integral_norm boseEnergyTerm_integrable hN).unique hS

/-- Rescale the energy integral at every positive inverse temperature. -/
theorem oneDate_boseEnergyIntegral_scaled {β : ℝ} (hβ : 0 < β) :
    (∫ x : ℝ in Ioi 0, x ^ 3 / (Real.exp (β * x) - 1)) =
      β⁻¹ ^ 4 * (Real.pi ^ 4 / 15) := by
  let F (x : ℝ) := x ^ 3 / (Real.exp x - 1)
  calc
    _ = ∫ x : ℝ in Ioi 0, β⁻¹ ^ 3 * F (β * x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp [F]
      have hScale : β⁻¹ ^ 3 * (β * x) ^ 3 = x ^ 3 := by
        rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
      rw [← mul_div_assoc, hScale]
    _ = β⁻¹ ^ 3 * (β⁻¹ * ∫ x : ℝ in Ioi 0, F x) := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi F 0 hβ, mul_zero, smul_eq_mul]
    _ = _ := by
      rw [show (∫ x : ℝ in Ioi 0, F x) = Real.pi ^ 4 / 15 from oneDate_boseEnergyIntegral]
      ring

end QG.Scalar.Laboratory
