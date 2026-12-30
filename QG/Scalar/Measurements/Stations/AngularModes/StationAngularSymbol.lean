import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRotation
import QG.ScalarModel.ClassicalChart
import QG.Geometry.Constraints.Gauge

/-! The tangential quadratic symbol of a linear angular phase. -/

noncomputable section

open QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A real linear phase in the normalized height and azimuth coordinates. -/
def stationAngularSlope (l u : ℝ) : Function3 := fun x =>
  l * stationAngularCoord x 1 + u * stationAngularCoord x 2

/-- On the unit sphere the symbol is the squared norm of the tangential gradient. -/
def stationAngularSymbol (f : Function3) (x : Space3) : ℝ :=
  (∑ i : Axis, (partialD f i x)^2) -
    ∑ i : Axis, ∑ k : Axis, x i * x k * partialD f i x * partialD f k x

private def slopeLinear (l u : ℝ) : Space3 →L[ℝ] ℝ :=
  l • EuclideanSpace.proj 1 + u • EuclideanSpace.proj 2

theorem stationAngularSymbol_scale (l u a : ℝ) (x : Space3) :
    stationAngularSymbol (stationAngularSlope (a*l) (a*u)) x =
      a^2 * stationAngularSymbol (stationAngularSlope l u) x := by
  have hScale : stationAngularSlope (a*l) (a*u) = fun y => a * stationAngularSlope l u y := by
    funext y
    unfold stationAngularSlope
    ring
  simp only [hScale, stationAngularSymbol, QG.Geometry.partialD_scale, Fin.sum_univ_three]
  ring

theorem stationAngularSymbol_lower (l u : ℝ) {x : Space3} (h : ‖x‖ = 1)
    (hx : x 0 ≠ 0) : u^2 ≤ stationAngularSymbol (stationAngularSlope l u) x := by
  let v (i : Axis) := partialD (stationAngularSlope l u) i x
  have hAzimuth : partialD (slopeLinear l u) 2 (stationAngularCoord x) = u := by
    rw [partialD, ContinuousLinearMap.fderiv]
    norm_num [slopeLinear, axis, PiLp.single_apply, smul_eq_mul, EuclideanSpace.proj]
  have hRot : x 0 * v 1 - x 1 * v 0 = u :=
    (stationAngularCoord_rotation hx (slopeLinear l u) (slopeLinear l u).differentiableAt).trans
      hAzimuth
  have hNorm : (x 0)^2 + (x 1)^2 + (x 2)^2 = 1 := by
    calc
      _ = ‖x‖^2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      _ = 1 := by rw [h, one_pow]
  have hSquares : stationAngularSymbol (stationAngularSlope l u) x =
      (x 0 * v 1 - x 1 * v 0)^2 + (x 0 * v 2 - x 2 * v 0)^2 +
        (x 1 * v 2 - x 2 * v 1)^2 := by
    change (∑ i : Axis, (v i)^2) - (∑ i : Axis, ∑ k : Axis, x i * x k * v i * v k) = _
    simp only [Fin.sum_univ_three]
    linear_combination -((v 0)^2 + (v 1)^2 + (v 2)^2) * hNorm
  rw [hSquares, hRot, add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem stationAngularSlope_smooth (l u : ℝ) {x : Space3} (hx : x 0 ≠ 0) :
    ContDiffAt ℝ ∞ (stationAngularSlope l u) x :=
  (slopeLinear l u).contDiff.contDiffAt.comp x (stationAngularCoord_smooth hx)

end QG.Scalar.Measurements.Stations
