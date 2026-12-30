import QG.Scalar.Geometry.Radial.Evolution.RadialCentreConformalRate

/-! The single additional temporal price for the radial symmetrizer. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry QG.Geometry.Hamiltonian

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private radialWeightExponent from QG.Scalar.Geometry.Radial.Evolution.RadialTemporalWeight

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- A compact-date spatial sup bound on the actual lapse rate is sufficient
for the temporal bound on every square-root principal weight. The conformal
rate bound follows from the selected slab and its first spatial shift and
conformal estimates. -/
theorem radial_centre_sqrt_weight_rate_bound_of_lapse (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {L : ℝ} (hL : 0 ≤ L)
    (hLapse : ∀ t ∈ K, ∀ x : Space3, |deriv (fun s => (A.a s).2.1 x) t| ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ x c j,
      |deriv (fun s => Real.sqrt (radialPrincipalWeight A s x c j)) t| ≤ C := by
  obtain ⟨G, hG, hConformal⟩ := radial_centre_conformal_temporal_rate_bound A hK
  obtain ⟨B, hB, hAux⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK 0
  obtain ⟨m, hm, _, _, hWeight⟩ := radial_principal_weight_margins_on_compact A hK
  let D := L * (1 + B) + (1 + B) * (G * (3 / 2))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D / (2 * Real.sqrt m), by positivity, fun t ht x c j => ?_⟩
  let z := A.a t
  let U := 1 + z.1.1 x
  let N := 1 + z.2.1 x
  let p := radialWeightExponent c j
  let W := radialPrincipalWeight A t x c j
  let X := generator units (Energy.data (A.y t)) (Energy.potentials z) (1 + z.2.1) z.2.2 x
  have hU₁ : 1 ≤ U := by
    change 1 ≤ 1 + (A.a t).1.1 x
    rw [((A.lift t).2.2.2.1 x).1]
    have hψ := regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift t)) x
    linarith only [one_le_pow₀ hψ (n := 4)]
  have hBound (q : AuxiliarySlot) : |auxiliarySlot z q x| ≤ B :=
    Real.norm_eq_abs _ ▸ (hAux t ht q [] (by simp)).1 x
  have hU₂ : U ≤ 1 + B := add_le_add_right ((abs_le.mp (hBound (false, none))).2) 1
  have hN : |N| ≤ 1 + B := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    exact add_le_add_right (hBound (true, none)) 1
  have hp₁ : p ≤ 1 := by cases c <;> cases j <;> norm_num [p, radialWeightExponent]
  have hp₂ : |p| ≤ 3 / 2 := by cases c <;> cases j <;> norm_num [p, radialWeightExponent]
  have hUP : |U ^ p| ≤ 1 + B := by
    rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hU₁) _)]
    exact ((Real.rpow_le_rpow_of_exponent_le hU₁ hp₁).trans_eq (Real.rpow_one U)).trans hU₂
  have hUP' : |p * U ^ (p - 1)| ≤ 3 / 2 := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hU₁) _)]
    have h := mul_le_mul hp₂ (Real.rpow_le_one_of_one_le_of_nonpos hU₁ (sub_nonpos.mpr hp₁))
      (Real.rpow_nonneg (zero_le_one.trans hU₁) _) (by norm_num : 0 ≤ (3 / 2 : ℝ))
    simpa only [mul_one] using h
  have hTrace : |X.metric.trace / 3| ≤ G := by
    rw [← (radial_centre_conformal_temporal_rate A t x).deriv]
    exact hConformal t ht x
  have hDen := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hWeight t ht x c j).1)
    (by norm_num : 0 ≤ (2 : ℝ))
  have hDen₁ : 0 < 2 * Real.sqrt m := by positivity
  have hDen₂ : 0 < 2 * Real.sqrt W := hDen₁.trans_le hDen
  rw [(radial_centre_sqrt_weight_temporal_rate A t x c j).deriv]
  change |(deriv (fun s => (A.a s).2.1 x) t * U ^ p +
    N * (X.metric.trace / 3 * (p * U ^ (p - 1)))) / (2 * Real.sqrt W)| ≤ _
  rw [abs_div, abs_of_nonneg hDen₂.le]
  apply (div_le_div_of_nonneg_right ?_ hDen₂.le).trans (div_le_div_of_nonneg_left hD hDen₁ hDen)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (hLapse t ht x) hUP (abs_nonneg _) hL)
    (mul_le_mul hN (mul_le_mul hTrace hUP' (abs_nonneg _) hG) (by positivity) (by positivity))

end QG.Scalar.Geometry.Dirichlet
