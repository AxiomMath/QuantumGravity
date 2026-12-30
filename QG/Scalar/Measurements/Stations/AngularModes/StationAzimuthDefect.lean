import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthProject
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Card

/-! Coordinate bounds on the azimuthal projection defect. -/

noncomputable section

open Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Either an omitted-frequency bound or a full degree bound controls each
original-coordinate defect. -/
theorem stationAzimuth_defect {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (w : ι → ℝ) (hR : R * Rᵀ = 1) (hR' : Rᵀ * R = 1)
    (S : Set ℝ) (z : ι → ℝ) {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h : (∀ j, w j ∉ S → a * |R.mulVec z j| ≤ C) ∨ (∀ j, a * |z j| ≤ C)) (i : ι) :
    a * |z i - (stationAzimuthProject R w S).mulVec z i| ≤ (Fintype.card ι:ℝ) * C := by
  classical
  let y := z - (stationAzimuthProject R w S).mulVec z
  have hDefect : (∑ j, (y j)^2) = ∑ j, if w j ∈ S then 0 else (R.mulVec z j)^2 :=
    (stationAzimuth_project R w hR hR' S).2.2.2 z
  have hSquare {x : ℝ} (hx : a * |x| ≤ C) : a^2 * x^2 ≤ C^2 := by
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg ha (abs_nonneg x)) hx 2
  have hSum : a^2 * (∑ j, (y j)^2) ≤ ∑ _j : ι, C^2 := by
    rcases h with hOmitted | hAll
    · rw [hDefect, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : w j ∈ S
      · simpa only [ite_eq_left hj, mul_zero] using sq_nonneg C
      · simpa only [ite_eq_right hj] using hSquare (hOmitted j hj)
    · have hNorm : (∑ j, (R.mulVec z j)^2) = ∑ j, (z j)^2 := by
        calc
          _ = (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := by simp only [dotProduct, pow_two]
          _ = z ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ z)) := (dotProduct_transpose_mulVec R z (R *ᵥ z)).symm
          _ = _ := by simp only [mulVec_mulVec, hR', one_mulVec, dotProduct, pow_two]
      calc
        _ ≤ a^2 * (∑ j, (R.mulVec z j)^2) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
          rw [hDefect]
          apply Finset.sum_le_sum
          intro j _
          by_cases hj : w j ∈ S <;> simp [hj, sq_nonneg]
        _ = a^2 * (∑ j, (z j)^2) := by rw [hNorm]
        _ ≤ _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => hSquare (hAll j)
  have hCoord : (y i)^2 ≤ ∑ j, (y j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
  have hCard : 0 ≤ (Fintype.card ι:ℝ) := Nat.cast_nonneg _
  have hCardOne : 1 ≤ (Fintype.card ι:ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  have hCardSquare : (Fintype.card ι:ℝ) ≤ (Fintype.card ι:ℝ)^2 := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hCardOne hCard
  apply (sq_le_sq₀ (mul_nonneg ha (abs_nonneg (y i))) (mul_nonneg hCard hC)).mp
  calc
    (a * |y i|)^2 ≤ a^2 * (∑ j, (y j)^2) := by
      rw [mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left hCoord (sq_nonneg a)
    _ ≤ (Fintype.card ι:ℝ) * C^2 := by simpa using hSum
    _ ≤ ((Fintype.card ι:ℝ) * C)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hCardSquare (sq_nonneg C)

end QG.Scalar.Measurements.Stations
