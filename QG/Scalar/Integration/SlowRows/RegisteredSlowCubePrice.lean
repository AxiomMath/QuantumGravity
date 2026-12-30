import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddlePrice
import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeBounds

/-! The contact price on sharp input and output counts, including the
coefficient decay for the raising estimate. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson
open private radialDyad_pos radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The middle and two outer mode costs from input count `M` to count `M+3`. -/
def slowCubePrice (N k M : ℕ) : ℝ :=
  slowMiddlePrice k M * ((Fintype.card (Spins 1) : ℝ) * (slowCubeBound N k)^2) *
    Real.sqrt ((M : ℝ) + 3) * Real.sqrt M

theorem slowCubePrice_nonneg (N k M : ℕ) : 0 ≤ slowCubePrice N k M := by
  unfold slowCubePrice
  exact mul_nonneg (mul_nonneg (mul_nonneg (slowMiddlePrice_nonneg k M) (by positivity))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

private theorem slow_cube_outer_price (M : ℕ) :
    Real.sqrt ((M : ℝ) + 3) * Real.sqrt M ≤ 2 * (M : ℝ) := by
  by_cases hM : M = 0
  · simp [hM]
  have hOne : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hArg : (M : ℝ) + 3 ≤ 4 * (M : ℝ) := by linarith
  calc
    _ ≤ Real.sqrt (4 * (M : ℝ)) * Real.sqrt M :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hArg) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num,
        mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg M)]

/-- A constant depending only on the cube resolution pays for all shells
and all sharp input counts, including the vacuum. -/
theorem slow_cube_price (N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (k M : ℕ),
    3 * slowCubePrice N k M ≤ B * (1 + Real.log (r k))^4 * (r k)^3 *
      ((M : ℝ) ^ (3/2 : ℝ) + r k ^ (1/512 : ℝ) * M) := by
  let D : ℝ := 1 + (Real.log 2)⁻¹
  let s : ℝ := Fintype.card (Spins 1)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 1 ≤ D := le_add_of_nonneg_right (inv_nonneg.mpr hLogTwo.le)
  have hDLog : 1 ≤ D * Real.log 2 := by
    dsimp only [D]
    rw [add_mul, one_mul, inv_mul_cancel₀ hLogTwo.ne']
    linarith
  refine ⟨48 * D * s * (96 * N : ℝ)^3, by positivity, ?_⟩
  intro k M
  let b := 1 + Real.log (r k)
  let P := r k ^ (1/512 : ℝ)
  have hr := radialDyad_pos k
  have hb : 0 ≤ b := by dsimp [b]; linarith [Real.log_nonneg (radialDyad_one_le k)]
  have hP : 0 ≤ P := Real.rpow_nonneg hr.le _
  have hk : (k : ℝ) + 1 ≤ D * b := calc
    _ ≤ (k : ℝ) * (D * Real.log 2) + D :=
      add_le_add (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hDLog (Nat.cast_nonneg k)) hD
    _ = _ := by
      change _ = D * (1 + Real.log (r k))
      rw [r, Real.log_pow]
      ring
  have hOne : 1 ≤ D * b := (le_add_of_nonneg_left (Nat.cast_nonneg k)).trans hk
  have hMiddle : slowMiddlePrice k M ≤ 8 * (D * b) * (Real.sqrt (M : ℝ) + P) := calc
    _ ≤ 8 * ((D * b) * Real.sqrt (M : ℝ) + (D * b) * P) := by
      unfold slowMiddlePrice
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_right hk hP)) (by norm_num)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (Real.sqrt_nonneg (M : ℝ))
    _ = _ := by ring
  have hCube : (slowCubeBound N k)^2 ≤ (96 * N : ℝ)^3 * (r k)^3 * b^3 :=
    slow_cube_bound_sq N k
  have hPower : Real.sqrt (M : ℝ) * M = (M : ℝ) ^ (3/2 : ℝ) := calc
    _ = (M : ℝ) ^ (1/2 : ℝ) * (M : ℝ) ^ (1 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add' (Nat.cast_nonneg M) (by norm_num : (1/2 : ℝ) + 1 ≠ 0)]; norm_num
  calc
    _ = 3 * slowMiddlePrice k M * (s * (slowCubeBound N k)^2) *
        (Real.sqrt ((M : ℝ) + 3) * Real.sqrt M) := by unfold slowCubePrice s; ring
    _ ≤ 3 * (8 * (D * b) * (Real.sqrt (M : ℝ) + P)) *
        (s * ((96 * N : ℝ)^3 * (r k)^3 * b^3)) * (2 * (M : ℝ)) := by
      have hMiddle₀ := slowMiddlePrice_nonneg k M
      have hs : 0 ≤ s := by dsimp [s]; positivity
      have hModes := mul_le_mul_of_nonneg_left hCube hs
      have hFactors := mul_le_mul
        (mul_le_mul_of_nonneg_left hMiddle (by norm_num : (0 : ℝ) ≤ 3))
        hModes (by positivity) (by positivity)
      exact mul_le_mul hFactors (slow_cube_outer_price M) (by positivity) (by positivity)
    _ = _ := by
      change _ = (48 * D * s * (96 * N : ℝ)^3) * b^4 * (r k)^3 *
        ((M : ℝ) ^ (3/2 : ℝ) + P * M)
      rw [← hPower]
      ring

/-- The coefficient decay removes four dyadic powers, yielding the
raising price with exponent `p+4`. -/
theorem slow_cube_scaled_price (N p : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k M : ℕ,
      C * (1 + Real.log (r k)) ^ p / (r k)^4 * (3 * slowCubePrice N k M) ≤
      B * (1 + Real.log (r k)) ^ (p+4) *
        ((r k)⁻¹ * ((M : ℝ) ^ (3/2 : ℝ) + r k ^ (1/512 : ℝ) * M)) := by
  obtain ⟨B, hB, hPrice⟩ := slow_cube_price N
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  intro k M
  let b := 1 + Real.log (r k)
  let q := (M : ℝ) ^ (3/2 : ℝ) + r k ^ (1/512 : ℝ) * M
  have hr := radialDyad_pos k
  have hb : 0 ≤ b := by dsimp [b]; linarith [Real.log_nonneg (radialDyad_one_le k)]
  change C * b^p / (r k)^4 * (3 * slowCubePrice N k M) ≤
    (C * B) * b^(p+4) * ((r k)⁻¹ * q)
  calc
    _ ≤ C * b^p / (r k)^4 * (B * b^4 * (r k)^3 * q) :=
      mul_le_mul_of_nonneg_left (hPrice k M) (by positivity)
    _ = _ := by
      rw [pow_add]
      field_simp [hr.ne']

end QG.Scalar.Integration.RegisteredSplitting
