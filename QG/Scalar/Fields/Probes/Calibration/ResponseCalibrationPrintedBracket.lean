import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationTableLaboratoryPrice

/-! Compare the transported price with the normalized Volume I bracket. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Canonical.RadialDelay

/-- On the original momentum lists, the literal squared gate removes
the two extra count mass factors in the annular assignment sum. -/
theorem responseCalibration_installedAnnularPrice_le_printed (c : Constants)
    (W : Windows) (start cap : ℝ) (T U : Finset ℤ) (d : ℕ) (hl : Late c W d)
    {m : ℕ} (k : Shell m) :
    let r := (2 : ℝ)^d
    let j := W.stage r
    let x (e : ℤ) := responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d
    let A := ∑ e ∈ responseCalibrationRetainedRings j, calibrationAnnulusWeight e * x e^2
    let C := ∑ e ∈ responseCalibrationRetainedRings j, (2 : ℝ)^e * calibrationAnnulusWeight e * x e^2
    let H := ∑ e ∈ T, x e
    let Y := ∑ e ∈ U, Real.sqrt ((2 : ℝ)^e) * x e
    let g := gateValue c W start cap d k
    responseCalibrationInstalledAnnularPrice c W start cap T U d k ≤
      max 1 (2 * (c.hbar⁻¹)^2) *
        (if g ≠ 0 then r * ((1+C/A) * H^2 * Y + Real.exp (-(j : ℝ))) else 0) := by
  intro r j x A C H Y g
  change (if g ≠ 0 then r * (g^2 * (A^2 + 2*A*C) * H^2 * Y + Real.exp (-(j : ℝ))) else 0) ≤ _
  by_cases hg : g = 0
  · simp [hg]
  rw [ite_eq_left hg, ite_eq_left hg]
  let J := max 1 (2 * (c.hbar⁻¹)^2)
  have hJ : 1 ≤ J := le_max_left _ _
  have hA : 0 ≤ A := Finset.sum_nonneg fun e _ =>
    mul_nonneg (by unfold calibrationAnnulusWeight; positivity) (sq_nonneg _)
  have hC : 0 ≤ C := Finset.sum_nonneg fun e _ =>
    mul_nonneg (mul_nonneg (by positivity) (by unfold calibrationAnnulusWeight; positivity))
      (sq_nonneg _)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun e _ =>
    mul_nonneg (Real.sqrt_nonneg _) (responseCalibration_annularAmplitude_nonnegative k _ d)
  have hgA := responseCalibration_gate_countMass_le c W start cap d m k hl
  change |g| * responseCalibrationCountMass (BH.r d) j k ≤ c.hbar⁻¹ at hgA
  rw [responseCalibration_countMass_eq_rings d j m k] at hgA
  change |g| * A ≤ c.hbar⁻¹ at hgA
  have hgA₂ : g^2 * A^2 ≤ (c.hbar⁻¹)^2 := by
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg (abs_nonneg g) hA) hgA 2
  have hFactor : g^2 * (A^2 + 2*A*C) ≤ J * (1+C/A) := by
    by_cases ha : A = 0
    · simp [ha, zero_le_one.trans hJ]
    have hIdentity : g^2 * (A^2 + 2*A*C) = (g^2*A^2) * (1+2*(C/A)) := by
      field_simp [ha]
    rw [hIdentity]
    have hQ : 0 ≤ C/A := div_nonneg hC hA
    calc
      _ ≤ (c.hbar⁻¹)^2 * (1+2*(C/A)) := mul_le_mul_of_nonneg_right hgA₂ (by positivity)
      _ ≤ (2*(c.hbar⁻¹)^2) * (1+C/A) := by nlinarith only [sq_nonneg c.hbar⁻¹]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hMain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactor (sq_nonneg H)) hY
  have hError := le_mul_of_one_le_left (Real.exp_pos (-(j : ℝ))).le hJ
  calc
    _ ≤ r * (J * (1+C/A) * H^2 * Y + J * Real.exp (-(j : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hMain hError) (by dsimp [r]; positivity)
    _ = _ := by change _ = J * _; ring

end QG.Scalar.Scattering.ParticleCalibration
