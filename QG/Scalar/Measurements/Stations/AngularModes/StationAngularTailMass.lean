import QG.Scalar.Measurements.Stations.AngularModes.StationOddCoefficients
import Mathlib.Algebra.Order.Chebyshev

/-! Transfer of rapid weighted column bounds to the full station array. -/

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A uniform squared column bound gives a bound on the weighted array mass
with a factor equal to the number of angular columns. -/
theorem StationOddMenu.tail_mass {N : ℕ} {k : Scale N} {O : Fin 5 → Disk}
    (M : StationOddMenu k O) (p : ModeIndex → ℝ) (hp : ∀ m, 0 ≤ p m) {C : ℝ}
    (h : ∀ i, Summable (fun m => p m * (M.column i m)^2) ∧
      (∑' m, p m * (M.column i m)^2) ≤ C)
    (A : Layout k) (a : A.Ports → Bool → ℝ) :
    Summable (fun m => p m * M.modeMass A a m) ∧
      (∑' m, p m * M.modeMass A a m) ≤
        (k.cols:ℝ) * k.s * 5 * C * ∑ j, ∑ s, (a j s)^2 := by
  have hCard : (Fintype.card (Fin k.cols × Fin k.s × Fin 5):ℝ) = (k.cols:ℝ) * k.s * 5 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  have hRow (v : Fin k.cols × Fin k.s × Fin 5 → ℝ) :
      ∃ z : ℝ, HasSum (fun m => p m * (∑ i, v i * M.column i m)^2) z ∧
        z ≤ (k.cols:ℝ) * k.s * 5 * C * ∑ i, (v i)^2 := by
    let bound (m : ModeIndex) := (∑ i, (v i)^2) * ∑ i, p m * (M.column i m)^2
    have hBound : HasSum bound
        ((∑ i, (v i)^2) * ∑ i, ∑' m, p m * (M.column i m)^2) :=
      (hasSum_sum (s := Finset.univ) fun i _ => (h i).1.hasSum).mul_left _
    have hLe (m : ModeIndex) : p m * (∑ i, v i * M.column i m)^2 ≤ bound m := by
      calc
        _ ≤ p m * ((∑ i, (v i)^2) * ∑ i, (M.column i m)^2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v
            (fun i => M.column i m)) (hp m)
        _ = _ := by
          dsimp only [bound]
          rw [← Finset.mul_sum]
          ring
    have hSumm := Summable.of_nonneg_of_le (fun m => mul_nonneg (hp m) (sq_nonneg _))
      hLe hBound.summable
    refine ⟨_, hSumm.hasSum, ?_⟩
    calc
      _ ≤ ∑' m, bound m := hSumm.tsum_le_tsum hLe hBound.summable
      _ = (∑ i, (v i)^2) * ∑ i, ∑' m, p m * (M.column i m)^2 := hBound.tsum_eq
      _ ≤ (∑ i, (v i)^2) * ∑ _ : Fin k.cols × Fin k.s × Fin 5, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i).2)
          (Finset.sum_nonneg fun i _ => sq_nonneg (v i))
      _ = (k.cols:ℝ) * k.s * 5 * C * ∑ i, (v i)^2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard]
        ring
  obtain ⟨z, hz, hLe⟩ := M.modeMass_weighted A a p hRow
  exact ⟨hz.summable, hz.tsum_eq.trans_le hLe⟩


end QG.Scalar.Measurements.Stations
