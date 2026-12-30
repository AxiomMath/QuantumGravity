import Mathlib.Algebra.BigOperators.Field
import QG.Scalar.Measurements.Stations.Cells.StationCellAngular
import QG.Scalar.Measurements.Stations.Cells.StationCellLinear
import QG.Scalar.Measurements.Stations.Cells.StationCellRate
import QG.Scalar.Measurements.Stations.Cells.StationCellTransverse

/-! Scaled conformal differentiation of the angular expansion on the closed cell. -/

open Set
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations.StationCellWave

set_option autoImplicit false

/-- The angular expansion in normalized jet coefficients commutes with
scaled conformal differentiation throughout the closed cell. -/
theorem transverse_rate (W : StationCellWave) (f : ℝ → ℝ) (a : ℝ) (j l : ℕ)
    (hD : ∀ m x, x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) →
      DifferentiableAt ℝ (stationCellRate W.rate (W.transverse f a j) m) x)
    (hJ : ∀ k m x, x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) →
      DifferentiableAt ℝ (stationCellRate W.rate (W.normalized.jet f j k) m) x)
    {x : ℝ} (hx : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    stationCellRate W.rate (W.transverse f a j) l x =
      ∑ k : Fin (j + 1), (a * W.width ^ 2) ^ k.val / W.width ^ j *
        stationCellRate W.rate (W.normalized.jet f j k.val) l x := by
  induction l generalizing x with
  | zero =>
    change (∑ k ∈ Finset.range (j + 1), a ^ k * W.jet f j k x) / W.width ^ j =
      ∑ k : Fin (j + 1), (a * W.width ^ 2) ^ k.val / W.width ^ j * W.normalized.jet f j k.val x
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      (a * W.width ^ 2) ^ k / W.width ^ j * W.normalized.jet f j k x), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [W.jet_normalized f j k, mul_pow, ← pow_mul]
    ring
  | succ l ih =>
    let c (k : Fin (j + 1)) := (a * W.width ^ 2) ^ k.val / W.width ^ j
    have hd := stationCellLinear_deriv c hx (hD l x hx) (fun k => hJ k.val l x hx)
      (fun z hz => ih hz)
    change W.rate x * deriv (stationCellRate W.rate (W.transverse f a j) l) x =
      ∑ k : Fin (j + 1), c k * (W.rate x * deriv
        (stationCellRate W.rate (W.normalized.jet f j k.val) l) x)
    rw [hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm (W.rate x) (c k) _


end QG.Scalar.Measurements.Stations.StationCellWave
