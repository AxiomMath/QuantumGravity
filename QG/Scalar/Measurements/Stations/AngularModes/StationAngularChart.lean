import QG.Scalar.Measurements.Stations.AngularModes.StationAngularChartDefs

/-! The signed angular chart and its inverse on the positive horizontal half-space. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

private theorem angularHeight_sqrtArg_pos {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < 1-z^2 := by
  have h₁ : 0 < 1-z := sub_pos.mpr hz.2
  have h₂ : 0 < 1+z := by linarith only [hz.1]
  nlinarith only [mul_pos h₁ h₂]

/-- On the chart's height interval, its angular point lies on the unit sphere. -/
theorem stationAngularPoint_unit {d z : ℝ} (hd : d^2 = 1)
    (hz : z ∈ Set.Ioo (-1:ℝ) 1) (φ : ℝ) :
    ‖stationAngularPoint d z φ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow]
  change (d * Real.sqrt (1-z^2) * Real.cos φ)^2 +
    (d * Real.sqrt (1-z^2) * Real.sin φ)^2 + z^2 = 1
  calc
    _ = d^2 * (Real.sqrt (1-z^2))^2 * (Real.sin φ^2 + Real.cos φ^2) + z^2 := by ring
    _ = 1 := by
      rw [hd, Real.sq_sqrt (angularHeight_sqrtArg_pos hz).le, Real.sin_sq_add_cos_sq]
      ring

/-- A ray lies in the signed half-space and its Cartesian coordinates recover
the prescribed radius, height and azimuth. -/
theorem stationAngularRay_coord {d : ℝ} (hd : d^2 = 1) {p : Space3}
    (hp : p ∈ stationAngularDomain) :
    0 < d * stationAngularRay d p 0 ∧ stationAngularCoord (stationAngularRay d p) = p := by
  obtain ⟨hr, hz, hφ⟩ := hp
  have hRoot := Real.sqrt_pos.mpr (angularHeight_sqrtArg_pos hz)
  have hCos := Real.cos_pos_of_mem_Ioo hφ
  have hd₀ : d ≠ 0 := by rintro rfl; norm_num at hd
  have hNorm : ‖stationAngularRay d p‖ = p 0 := by
    rw [stationAngularRay, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      stationAngularPoint_unit hd hz, mul_one]
  have hFactor : p 0 * (d * Real.sqrt (1-(p 1)^2)) ≠ 0 :=
    mul_ne_zero hr.ne' (mul_ne_zero hd₀ hRoot.ne')
  have hTan : stationAngularRay d p 1 / stationAngularRay d p 0 = Real.tan (p 2) := by
    change (p 0 * ((d * Real.sqrt (1-(p 1)^2)) * Real.sin (p 2))) /
      (p 0 * ((d * Real.sqrt (1-(p 1)^2)) * Real.cos (p 2))) = Real.tan (p 2)
    rw [Real.tan_eq_sin_div_cos, ← mul_assoc (p 0) _ (Real.sin (p 2)),
      ← mul_assoc (p 0) _ (Real.cos (p 2)), mul_div_mul_left _ _ hFactor]
  constructor
  · change 0 < d * (p 0 * (d * Real.sqrt (1-(p 1)^2) * Real.cos (p 2)))
    calc
      _ < p 0 * (Real.sqrt (1-(p 1)^2) * Real.cos (p 2)) := mul_pos hr (mul_pos hRoot hCos)
      _ = _ := by
        calc
          _ = d^2 * (p 0 * (Real.sqrt (1-(p 1)^2) * Real.cos (p 2))) := by rw [hd, one_mul]
          _ = _ := by ring
  · ext j
    fin_cases j
    · exact hNorm
    · change (p 0 * p 1) / ‖stationAngularRay d p‖ = p 1
      rw [hNorm, mul_div_cancel_left₀ _ hr.ne']
    · change Real.arctan (stationAngularRay d p 1 / stationAngularRay d p 0) = p 2
      rw [hTan, Real.arctan_tan hφ.1 hφ.2]

/-- Every point of the signed half-space has admissible coordinates, and its ray
recovers that point. -/
theorem stationAngularCoord_ray {d : ℝ} (hd : d^2 = 1) {x : Space3} (hx : 0 < d*x 0) :
    stationAngularCoord x ∈ stationAngularDomain ∧ stationAngularRay d (stationAngularCoord x) = x := by
  have hx₀ : x 0 ≠ 0 := by intro h; rw [h, mul_zero] at hx; exact (lt_irrefl _ hx)
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => hx₀ (by simp [h]))
  have hNormSq : ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hzAbs : |x 2| < ‖x‖ := by
    apply (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs, hNormSq]
    linarith only [sq_pos_of_ne_zero hx₀, sq_nonneg (x 1)]
  have hz : x 2 / ‖x‖ ∈ Set.Ioo (-1 : ℝ) 1 := by
    apply abs_lt.mp
    rwa [abs_div, abs_of_pos hr, div_lt_one hr]
  refine ⟨⟨hr, hz, Real.arctan_mem_Ioo _⟩, ?_⟩
  let R := Real.sqrt (1-(x 2 / ‖x‖)^2)
  let T := Real.sqrt (1+(x 1 / x 0)^2)
  have hT : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hRSq : R^2 = 1-(x 2 / ‖x‖)^2 := Real.sq_sqrt (angularHeight_sqrtArg_pos hz).le
  have hTSq : T^2 = 1+(x 1 / x 0)^2 := Real.sq_sqrt (by positivity)
  have hLateral : ‖x‖ * R = (d*x 0) * T := by
    apply (sq_eq_sq₀ (mul_nonneg hr.le hR) (mul_nonneg hx.le hT.le)).mp
    simp only [mul_pow, hRSq, hTSq, hd, one_mul]
    calc
      _ = ‖x‖^2 - (x 2)^2 := by field_simp [hr.ne']
      _ = (x 0)^2 + (x 1)^2 := by rw [hNormSq]; ring
      _ = _ := by field_simp [hx₀]
  have hSigned : ‖x‖ * (d*R) = x 0 * T := calc
    _ = d * (‖x‖ * R) := by ring
    _ = d^2 * x 0 * T := by rw [hLateral]; ring
    _ = _ := by rw [hd, one_mul]
  ext j
  fin_cases j
  · change ‖x‖ * (d*R * Real.cos (Real.arctan (x 1 / x 0))) = x 0
    rw [Real.cos_arctan]
    change ‖x‖ * (d*R * (1/T)) = x 0
    rw [← mul_assoc, hSigned, one_div, mul_assoc, mul_inv_cancel₀ hT.ne', mul_one]
  · change ‖x‖ * (d*R * Real.sin (Real.arctan (x 1 / x 0))) = x 1
    rw [Real.sin_arctan]
    change ‖x‖ * (d*R * ((x 1 / x 0)/T)) = x 1
    rw [← mul_assoc, hSigned]
    field_simp [hT.ne', hx₀]
  · change ‖x‖ * (x 2 / ‖x‖) = x 2
    rw [mul_div_cancel₀ _ hr.ne']


end QG.Scalar.Measurements.Stations
