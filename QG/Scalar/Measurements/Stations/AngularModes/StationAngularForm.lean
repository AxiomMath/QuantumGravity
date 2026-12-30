import QG.Scalar.Measurements.Stations.AngularModes.StationAngularMix
import QG.Scalar.Measurements.Stations.AngularModes.StationOddMenu

/-! The Gram quadratic form and the coefficient isometry of the odd menu. -/

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The squared odd-mode synthesis has sum equal to the Gram quadratic form. -/
theorem stationAngularGram_form {ι : Type} [Fintype ι]
    (g : ι → Function3) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (a : ι → ℝ) :
    HasSum (fun m => (∑ i, a i * stationOddColumn Barriers.modes (g i) m)^2)
      (∑ i, a i * (stationAngularGram g).mulVec a i) := by
  let f (i : ι) (m : ModeIndex) := stationOddColumn Barriers.modes (g i) m
  have hPair (i j : ι) : HasSum (fun m => f i m * f j m) (stationAngularGram g i j) := by
    have hs : Summable (fun m => f i m * f j m) := by
      simpa only [f, Polynomial.eval_one, one_mul] using
        (stationOddColumn_gram 1 (hg i).continuous (hg j)).summable
    exact hs.hasSum
  have hSum : HasSum (fun m => ∑ i, ∑ j, a i * (f i m * f j m) * a j)
      (∑ i, ∑ j, a i * stationAngularGram g i j * a j) :=
    hasSum_sum (s := Finset.univ) fun i _ =>
      hasSum_sum (s := Finset.univ) fun j _ => ((hPair i j).mul_left (a i)).mul_right (a j)
  convert hSum using 1
  · funext m
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      dsimp only [f]
      ring
  · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- On disjoint disks, the odd menu preserves the sum of squared coefficients. -/
theorem StationOddMenu.isometry {N : ℕ} {k : Scale N} {O : Fin 5 → Disk}
    (M : StationOddMenu k O)
    (hO : Pairwise fun i j => Disjoint (O i).region (O j).region)
    (a : Fin k.cols × Fin k.s × Fin 5 → ℝ) :
    HasSum (fun m => (∑ i, a i * M.column i m)^2) (∑ i, (a i)^2) := by
  let g (i : Fin k.cols × Fin k.s × Fin 5) : Function3 := M.test i.2.2 (i.1, i.2.1)
  have hg (i : Fin k.cols × Fin k.s × Fin 5) : ContDiff ℝ ∞ (g i) :=
    (M.supported i.2.2 (i.1, i.2.1)).1
  have hGram : stationAngularGram g = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact M.orthogonal hO i j
  simpa only [hGram, Matrix.one_mulVec, pow_two, g, StationOddMenu.column] using
    stationAngularGram_form g hg a

end QG.Scalar.Measurements.Stations
