import QG.Geometry.Constraints.MatrixVariation
import QG.Geometry.Constraints.Pressure

/-! The normal ADM metric velocity at a conformally flat, zero-momentum slice. -/

noncomputable section

open QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Geometry QG.Geometry.Hamiltonian in
theorem stationMomentum_speed {K : ℝ} (hK : 0 < K)
    {H P : ℝ → Mat3} {A T : Mat3} {N : ℝ → ℝ}
    (hH : MatVariation H A) (hP : MatVariation P T)
    (hN : DifferentiableAt ℝ N 0)
    (hH₀ : H 0 = K^2 • (1 : Mat3)) (hP₀ : P 0 = 0) (hT : T.trace = 0)
    (γ : ℝ) (i j : Axis) :
    HasDerivAt (fun s => N s * speed γ (H s) (P s) i j)
      (2 * N 0 * γ * K * T i j) 0 := by
  have hSymm : (H 0).IsSymm := by
    simp [hH₀, Matrix.IsSymm, Matrix.transpose_smul]
  have hDet : (H 0).det = (K^3)^2 := by
    rw [hH₀, Matrix.det_smul, Matrix.det_one, mul_one]
    change (K^2)^3 = (K^3)^2
    ring
  have hDetPos : 0 < (H 0).det := hDet.symm ▸ (by positivity : 0 < (K^3)^2)
  have hVolume : Real.sqrt (H 0).det = K^3 := by
    rw [hDet, Real.sqrt_sq (pow_nonneg hK.le _)]
  have hConformal : H 0 * T * H 0 = K^4 • T := by
    rw [hH₀, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← pow_add]
  have hProduct : MatVariation (fun s => H s * P s * H s) (K^4 • T) := by
    simpa [hP₀, hConformal] using (hH.mul hP).mul hH
  have hDotZero (M : Mat3) : dot3 M (P 0) = 0 := by
    simp [hP₀, dot3]
  have hDotT : dot3 (H 0) T = 0 := by
    rw [dot3_trace, hH₀, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hT, smul_zero]
  have hDot : HasDerivAt (fun s => dot3 (H s) (P s)) 0 0 := by
    simpa only [hDotZero, hDotT, add_zero] using hH.dot hP
  have hTraceTerm : HasDerivAt (fun s => (dot3 (H s) (P s) / 2) * H s i j) 0 0 := by
    simpa only [hDotZero, zero_div, zero_mul, add_zero] using (hDot.div_const 2).fun_mul (hH i j)
  let B (s : ℝ) := (H s * P s * H s) i j - (dot3 (H s) (P s) / 2) * H s i j
  have hB : HasDerivAt B (K^4 * T i j) 0 := by
    simpa only [Matrix.smul_apply, smul_eq_mul, sub_zero] using (hProduct i j).fun_sub hTraceTerm
  have hB₀ : B 0 = 0 := by
    dsimp only [B]
    rw [hDotZero, hP₀]
    simp
  have hFactor : DifferentiableAt ℝ (fun s => 2 * γ / Real.sqrt (H s).det) 0 :=
    ((hasDerivAt_const (0 : ℝ) (2 * γ)).div (hH.volume hSymm hDetPos)
      (Real.sqrt_pos.mpr hDetPos).ne').differentiableAt
  have h := (hN.fun_mul hFactor).hasDerivAt.fun_mul hB
  have hCoeff : N 0 * (2 * γ / K^3) * (K^4 * T i j) = 2 * N 0 * γ * K * T i j := by
    field_simp [hK.ne']
  rw [hB₀, mul_zero, zero_add, hVolume, hCoeff] at h
  simpa only [B, speed, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_assoc] using h

end QG.Scalar.Measurements.Stations
