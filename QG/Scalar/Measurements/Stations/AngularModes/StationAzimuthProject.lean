import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Disjoint

/-! Frequency-block projections in the original real basis. -/

noncomputable section

open Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Classical in
def stationAzimuthProject (R : Matrix ι ι ℝ) (w : ι → ℝ) (S : Set ℝ) : Matrix ι ι ℝ :=
  Rᵀ * Matrix.diagonal (fun i => if w i ∈ S then (1:ℝ) else 0) * R

open scoped Classical in
theorem stationAzimuth_project (R : Matrix ι ι ℝ) (w : ι → ℝ)
    (hR : R * Rᵀ = 1) (hR' : Rᵀ * R = 1) (S : Set ℝ) :
    let P := stationAzimuthProject R w S
    Pᵀ = P ∧ P * P = P ∧
      (∀ T : Set ℝ, Disjoint S T → P * stationAzimuthProject R w T = 0) ∧
      ∀ z : ι → ℝ, (∑ i, (z i - P.mulVec z i)^2) =
        ∑ i, if w i ∈ S then 0 else (R.mulVec z i)^2 := by
  intro P
  let d (T : Set ℝ) (i : ι) : ℝ := if w i ∈ T then 1 else 0
  have hP : P = Rᵀ * diagonal (d S) * R := rfl
  have hMul (T : Set ℝ) : P * stationAzimuthProject R w T =
      Rᵀ * (diagonal (d S) * diagonal (d T)) * R := by
    calc
      _ = Rᵀ * diagonal (d S) * (R * Rᵀ) * diagonal (d T) * R := by
        simp only [hP, stationAzimuthProject, d, mul_assoc]
      _ = _ := by rw [hR, mul_one, mul_assoc Rᵀ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hP, transpose_mul, transpose_transpose, diagonal_transpose, mul_assoc]
  · change P * stationAzimuthProject R w S = P
    have hD : (fun i => d S i * d S i) = d S := by
      funext i
      by_cases hi : w i ∈ S <;> simp [d, hi]
    rw [hMul, diagonal_mul_diagonal, hD, hP]
  · intro T hST
    have hD : (fun i => d S i * d T i) = 0 := by
      funext i
      by_cases hi : w i ∈ S
      · simp [d, hi, Set.disjoint_left.mp hST hi]
      · simp [d, hi]
    rw [hMul, diagonal_mul_diagonal, hD, diagonal_zero', mul_zero, zero_mul]
  intro z
  let y := z - P.mulVec z
  have hNorm : (∑ i, (y i)^2) = ∑ i, (R.mulVec y i)^2 := by
    calc
      _ = y ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ y)) := by
        simp only [mulVec_mulVec, hR', one_mulVec, dotProduct, pow_two]
      _ = _ := by
        rw [dotProduct_transpose_mulVec]
        simp only [dotProduct, pow_two]
  have hY : R.mulVec y = R.mulVec z - (diagonal (d S)).mulVec (R.mulVec z) := by
    simp only [y, mulVec_sub, hP, mulVec_mulVec, ← mul_assoc, hR, one_mul]
  change (∑ i, (y i)^2) = _
  rw [hNorm, hY]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.sub_apply, mulVec_diagonal]
  by_cases hi : w i ∈ S <;> simp [d, hi]

theorem stationAzimuth_commute (R M : Matrix ι ι ℝ) (w : ι → ℝ)
    (hR : Rᵀ * R = 1) (hM : ∀ i j, w i ≠ w j → (R * M * Rᵀ) i j = 0) (S : Set ℝ) :
    stationAzimuthProject R w S * M = M * stationAzimuthProject R w S := by
  classical
  let d (i : ι) : ℝ := if w i ∈ S then 1 else 0
  let D := diagonal d
  let A := R * M * Rᵀ
  have hComm : D * A = A * D := by
    ext i j
    change (diagonal d * A) i j = (A * diagonal d) i j
    rw [diagonal_mul, mul_diagonal]
    by_cases hij : w i = w j
    · simp only [d, hij, mul_comm]
    · have hZero : A i j = 0 := hM i j hij
      rw [hZero, mul_zero, zero_mul]
  change Rᵀ * D * R * M = M * (Rᵀ * D * R)
  calc
    _ = Rᵀ * (D * A) * R := by simp only [A, mul_assoc, hR, mul_one]
    _ = Rᵀ * (A * D) * R := by rw [hComm]
    _ = (Rᵀ * R) * M * Rᵀ * D * R := by simp only [A, mul_assoc]
    _ = _ := by simp only [hR, one_mul, mul_assoc]

end QG.Scalar.Measurements.Stations
