import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRaw
import QG.Scalar.Measurements.NullFaces.Flux.FaceParseval

/-! The odd read of a normalized raw angular carrier. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem StationAngularCutoff.raw_read_bound {O : Disk} {p : ℕ} (T : StationAngularCutoff O p)
    {N C : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C) (m : ℕ × ℕ) (j : ModeIndex) (r : ℕ)
    (h : (N+j.degree)^(r+2) * |QG.Scalar.Laboratory.solidCoefficient
      (fun x => T.bump x * stationAngularOsc ((p:ℝ)*m.1) ((p:ℝ)*m.2) 0 x)
      ⟨j.degree,j.component⟩| ≤ C) :
    N^2 * (N+j.degree)^r * |stationOddColumn Barriers.modes (T.raw N m) j| ≤ C := by
  by_cases hj : j.type = .odd
  · let f : Function3 := fun x => T.bump x * stationAngularOsc ((p : ℝ) * m.1) ((p : ℝ) * m.2) 0 x
    let a := QG.Scalar.Laboratory.solidCoefficient f ⟨j.degree, j.component⟩
    have hRead : readScalar Barriers.modes j (T.raw N m) = (N^2)⁻¹ * a := by
      unfold readScalar a QG.Scalar.Laboratory.solidCoefficient Harmonics.atMode
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun n => by
        simp only [T.raw_apply, f]
        ring
    have hNPos : 0 < N := lt_of_lt_of_le zero_lt_one hN
    have hDegree : (0 : ℝ) ≤ j.degree := Nat.cast_nonneg _
    have hAngular : 0 ≤ angular j := by unfold angular; positivity
    have hMultiplier : Real.sqrt (angular j * (angular j - 2)) ≤ (N+j.degree)^2 := by
      calc
        _ ≤ angular j := Real.sqrt_le_iff.mpr ⟨hAngular, by nlinarith only [hAngular]⟩
        _ ≤ (N+j.degree)^2 := by
          rw [angular, pow_two]
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    simp only [stationOddColumn, ite_eq_left hj, hRead, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg N)), abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ = (N^2 * (N^2)⁻¹) *
            ((N+j.degree)^r * Real.sqrt (angular j * (angular j - 2)) * |a|) := by ring
      _ = (N+j.degree)^r * Real.sqrt (angular j * (angular j - 2)) * |a| := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hNPos.ne'), one_mul]
      _ ≤ (N+j.degree)^r * (N+j.degree)^2 * |a| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMultiplier (by positivity))
          (abs_nonneg _)
      _ ≤ C := by simpa only [pow_add] using h
  · simpa only [stationOddColumn, ite_eq_right hj, abs_zero, mul_zero] using hC

end QG.Scalar.Measurements.Stations
