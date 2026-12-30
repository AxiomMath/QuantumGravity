import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRawRead
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthMode

/-! The actual odd read in a rotated basis of each harmonic degree. -/

noncomputable section

open MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open private angularIntegrable_pair from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation

set_option autoImplicit false

/-- A change of basis within one degree preserves the common odd multiplier
and the normalization of the raw carrier. -/
theorem StationAngularCutoff.azimuth_raw {O : Disk} {p : ℕ} (T : StationAngularCutoff O p)
    {N : ℝ} (hN : 1 ≤ N) (a : ℕ × ℕ) (m : ModeIndex)
    (R : Matrix (Fin (2*m.degree+1)) (Fin (2*m.degree+1)) ℝ)
    (i : Fin (2*m.degree+1)) :
    let Y := stationAzimuthMode Barriers.modes m.degree R i
    let z := fun j => stationOddColumn Barriers.modes (T.raw N a) {m with component := j}
    N^2 * |R.mulVec z i| ≤ (N+m.degree)^2 *
      |∫ n : Angle, (T.bump n.val * stationAngularOsc ((p:ℝ)*a.1) ((p:ℝ)*a.2) 0 n.val) *
        Y n.val ∂solid| := by
  intro Y z
  by_cases hm : m.type = .odd
  · let c := Real.sqrt (angular m * (angular m - 2))
    let f : Function3 := fun x => T.bump x * stationAngularOsc ((p:ℝ)*a.1) ((p:ℝ)*a.2) 0 x
    have hEntry (j : Fin (2*m.degree+1)) :
        z j = c * (∫ n : Angle, T.raw N a n.val * Barriers.modes.Y m.degree j n.val ∂solid) := by
      change (if m.type = .odd then
        (∫ n : Angle, T.raw N a n.val * Barriers.modes.Y m.degree j n.val ∂solid) * c
        else 0) = _
      rw [ite_eq_left hm, mul_comm]
    have hIntegral : (∫ n : Angle, T.raw N a n.val * Y n.val ∂solid) =
        ∑ j, R i j * (∫ n : Angle, T.raw N a n.val * Barriers.modes.Y m.degree j n.val ∂solid) := by
      calc
        _ = ∫ n : Angle, ∑ j, R i j * (T.raw N a n.val * Barriers.modes.Y m.degree j n.val) ∂solid := by
          apply integral_congr_ae
          exact ae_of_all _ fun n => by
            simp only [Y, stationAzimuthMode, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
        _ = _ := by
          rw [integral_finsetSum]
          · simp only [integral_const_mul]
          · intro j _
            exact (angularIntegrable_pair (T.raw_supported N a).1.continuous
              (Barriers.modes.smooth m.degree j 0).continuous).const_mul _
    have hRotated : R.mulVec z i = c * (∫ n : Angle, T.raw N a n.val * Y n.val ∂solid) := by
      rw [hIntegral, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hEntry, mul_left_comm]
    have hScale : (∫ n : Angle, T.raw N a n.val * Y n.val ∂solid) =
        (N^2)⁻¹ * (∫ n : Angle, f n.val * Y n.val ∂solid) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun n => by
        simp only [T.raw_apply, f]
        ring
    have hNPos : 0 < N := lt_of_lt_of_le zero_lt_one hN
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    have hAngular : 0 ≤ angular m := by unfold angular; positivity
    have hMultiplier : c ≤ (N+m.degree)^2 := by
      calc
        c ≤ angular m := Real.sqrt_le_iff.mpr ⟨hAngular, by nlinarith only [hAngular]⟩
        _ ≤ (N+m.degree)^2 := by
          rw [angular, pow_two]
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    change N^2 * |R.mulVec z i| ≤ (N+m.degree)^2 * |∫ n : Angle, f n.val * Y n.val ∂solid|
    rw [hRotated, hScale]
    simp only [abs_mul, abs_of_nonneg hc, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg N))]
    calc
      _ = (N^2 * (N^2)⁻¹) * (c * |∫ n : Angle, f n.val * Y n.val ∂solid|) := by ring
      _ = c * |∫ n : Angle, f n.val * Y n.val ∂solid| := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hNPos.ne'), one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hMultiplier (abs_nonneg _)
  · have hZero (j : Fin (2*m.degree+1)) : z j = 0 := by
      simp only [z, stationOddColumn, ite_eq_right hm]
    simp only [Matrix.mulVec, dotProduct, hZero, mul_zero, Finset.sum_const_zero, abs_zero]
    positivity

end QG.Scalar.Measurements.Stations
