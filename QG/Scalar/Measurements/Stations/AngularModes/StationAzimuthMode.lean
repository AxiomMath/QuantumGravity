import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthGenerator

/-! Real azimuthal modes and their normalization for the solid-angle measure. -/

noncomputable section

open MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private rotationDeriv from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private angularIntegrable_pair angularPairing_sum from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation

set_option autoImplicit false

/-- The harmonic combination with coefficients given by row `i` of `R`. -/
def stationAzimuthMode (H : Harmonics) (l : ℕ)
    (R : Matrix (Fin (2*l+1)) (Fin (2*l+1)) ℝ) (i : Fin (2*l+1)) : Function3 :=
  fun x => ∑ j, R i j * H.Y l j x

private theorem stationAzimuthMode_derivative (H : Harmonics) (l : ℕ)
    (R : Matrix (Fin (2*l+1)) (Fin (2*l+1)) ℝ) (i : Fin (2*l+1)) :
    rotationDeriv 0 1 (stationAzimuthMode H l R i) =
      stationAzimuthMode H l (R * stationAzimuthGenerator H l) i := by
  funext x
  have hPartial (a : Axis) : partialD (stationAzimuthMode H l R i) a x =
      ∑ j, R i j * partialD (H.Y l j) a x := by
    unfold stationAzimuthMode
    rw [QG.Geometry.partialD_sum Finset.univ (f := fun j y => R i j * H.Y l j y)
      (fun j _ => (contDiff_const.mul (H.smooth l j 1)).differentiable one_ne_zero x)]
    simp only [QG.Geometry.partialD_scale]
  have hGenerator := (stationAzimuth_generator H l).2
  calc
    rotationDeriv 0 1 (stationAzimuthMode H l R i) x =
        ∑ j, R i j * rotationDeriv 0 1 (H.Y l j) x := by
      simp only [rotationDeriv, hPartial, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = stationAzimuthMode H l (R * stationAzimuthGenerator H l) i x := by
      simp only [hGenerator, stationAzimuthMode, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        (mul_assoc _ _ _).symm

/-- An orthogonal row diagonalizing the squared generator gives a normalized
real eigenfunction on all of `Space3`. -/
theorem stationAzimuth_mode (H : Harmonics) (l : ℕ)
    (R : Matrix (Fin (2*l+1)) (Fin (2*l+1)) ℝ) (w : Fin (2*l+1) → ℝ)
    (hR : R * Rᵀ = 1)
    (h : R * stationAzimuthGenerator H l * stationAzimuthGenerator H l =
      Matrix.diagonal (fun i => -(w i)^2) * R) (i : Fin (2*l+1)) :
    let Y := stationAzimuthMode H l R i
    ContDiff ℝ 2 Y ∧
    (∀ x, rotationDeriv 0 1 (rotationDeriv 0 1 Y) x = -(w i)^2 * Y x) ∧
    (∫ n : Angle, (Y n.val)^2 ∂solid) = 1 := by
  intro Y
  have hY : ContDiff ℝ 2 Y :=
    ContDiff.sum fun j _ => contDiff_const.mul (H.smooth l j 2)
  refine ⟨hY, ?_, ?_⟩
  · intro x
    change rotationDeriv 0 1 (rotationDeriv 0 1 (stationAzimuthMode H l R i)) x = _
    rw [stationAzimuthMode_derivative, stationAzimuthMode_derivative, h]
    simp only [Y, stationAzimuthMode, Matrix.diagonal_mul, Finset.mul_sum, mul_assoc]
  · have hPair (j : Fin (2*l+1)) :
        (∫ n : Angle, Y n.val * H.Y l j n.val ∂solid) = R i j :=
      angularPairing_sum H (R i) j
    calc
      (∫ n : Angle, (Y n.val)^2 ∂solid) =
          ∫ n : Angle, ∑ j, R i j * (Y n.val * H.Y l j n.val) ∂solid := by
        apply integral_congr_ae
        filter_upwards with n
        calc
          (Y n.val)^2 = Y n.val * (∑ j, R i j * H.Y l j n.val) := pow_two _
          _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ = (R * Rᵀ) i i := by
        rw [integral_finsetSum]
        · simp only [integral_const_mul, hPair, Matrix.mul_apply, Matrix.transpose_apply]
        · intro j _
          exact (angularIntegrable_pair hY.continuous (H.smooth l j 0).continuous).const_mul _
      _ = 1 := by simp [hR]

end QG.Scalar.Measurements.Stations
