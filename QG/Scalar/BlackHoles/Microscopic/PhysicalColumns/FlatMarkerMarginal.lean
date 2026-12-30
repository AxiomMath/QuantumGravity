import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.FlatMarkerPhysical

/-! The exact squared density after integrating both relative momenta. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory
open scoped Classical

namespace QG.Scalar.Microscopic.FlatMarkerMarginal

open FlatMarkerEnvelope (flatEnvelope flatEnvelope_radius flatEnvelope_plateau)
open FlatMarkerPhysical (scalar)
open PhysicalCopyTrueMarker (profileConstants profileLength referenceScale referenceRadius dilation dilation_pos)
open private markerJacobian markerLength_pos from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysical

private theorem markerChart_smul (d : ℝ) (k : Shell 3) :
    oneDateMarkerChart (d • k) = (d • (oneDateMarkerChart k).1, d • (oneDateMarkerChart k).2) := by
  rw [oneDateMarkerChart_apply, oneDateMarkerChart_apply]
  simp only [Pi.smul_apply, Prod.smul_mk, Finset.smul_sum]

theorem scalar_chart (d : Constants) (a ρ : ℝ) (p : Space3) (v : MarkerRelative) :
    scalar d a ρ (oneDateMarkerChart.symm (p, v)) =
      Real.sqrt (markerJacobian d) *
        (flatEnvelope ρ (d.length • p) * oneDateMarkerRelative a (d.length • p) (d.length • v)) := by
  rw [scalar, oneDateMarkerWave, markerChart_smul, oneDateMarkerChart.apply_symm_apply]

/-- The squared angular centre density is the prescribed envelope density
with the three-dimensional Jacobian. The relative measure is product volume. -/
theorem angularCentreDensity (d : Constants) {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hw : ρ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) (p : Space3) :
    (∫ v : MarkerRelative, scalar d a ρ (oneDateMarkerChart.symm (p, v)) ^ 2) =
      d.length ^ 3 * flatEnvelope ρ (d.length • p) ^ 2 := by
  let D := d.length
  have hD : 0 < D := markerLength_pos d
  have hShell : Module.finrank ℝ (Shell 3) = 9 := by
    simp [Shell, Space3, Module.finrank_pi_fintype]
  let : (volume : Measure MarkerRelative).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Space3) (volume : Measure Space3)
  have hRelative : Module.finrank ℝ MarkerRelative = 6 := by
    simp [MarkerRelative, Space3]
  have hJac : markerJacobian d = D ^ 9 := by rw [markerJacobian, hShell]
  let q := D • p
  let f (v : MarkerRelative) := oneDateMarkerRelative a q v ^ 2
  have hPoint (v : MarkerRelative) :
      scalar d a ρ (oneDateMarkerChart.symm (p, v)) ^ 2 =
        (D ^ 9 * flatEnvelope ρ q ^ 2) * f (D • v) := by
    rw [scalar_chart, mul_pow, mul_pow, hJac, Real.sq_sqrt (pow_nonneg hD.le _), mul_assoc]
  simp_rw [hPoint]
  by_cases hq : flatEnvelope ρ q = 0
  · simp [q, D, hq]
  have hUnit := (oneDateMarkerRelative_unit ha ((flatEnvelope_radius hρ hq).trans_le hw)).2
  change (∫ v, f v) = 1 at hUnit
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f D (hR := hD.le),
    smul_eq_mul, hUnit, mul_one, hRelative]
  change D ^ 9 * flatEnvelope ρ q ^ 2 * (D ^ 6)⁻¹ = D ^ 3 * flatEnvelope ρ q ^ 2
  field_simp [hD.ne']

/-- For dimensionless physical total momentum P, the centre density is
exactly constant on the ball of radius λρ/2. The displayed factor converts
angular centre volume to dimensionless centre volume. -/
theorem copyTrue_centre_plateau (c : Constants) {q : ℕ} (hq : 0 < q) (τ : ℝ)
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    (p : Space3) (hp : ‖p‖ ≤ dilation q * referenceRadius q τ / (2 * c.length)) :
    let d := profileConstants c hq
    (∫ v : MarkerRelative,
      scalar d (referenceScale q) (referenceRadius q τ) (oneDateMarkerChart.symm (p, v)) ^ 2) =
      d.length ^ 3 / FlatMarkerEnvelope.envelopeMass (referenceRadius q τ) := by
  intro d
  have ha : 0 < referenceScale q := by unfold referenceScale; positivity
  have hρ : 0 < referenceRadius q τ := Real.rpow_pos_of_pos ha (-1 + τ)
  have hLen := markerLength_pos c
  have hD := dilation_pos hq
  have hProfile : 0 < d.length := markerLength_pos d
  rw [angularCentreDensity d ha hρ hw]
  have hp' : ‖d.length • p‖ ≤ referenceRadius q τ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hProfile.le, show d.length = c.length / dilation q from profileLength c hq]
    apply (mul_le_mul_of_nonneg_left hp (div_nonneg hLen.le hD.le)).trans_eq
    field_simp [hLen.ne', hD.ne']
  rw [flatEnvelope_plateau hρ hp', inv_pow,
    Real.sq_sqrt (FlatMarkerEnvelope.envelopeMass_pos hρ).le, div_eq_mul_inv]


/-- The exact plateau in dimensionless physical total momentum. Its
constant includes the angular-to-physical centre Jacobian, and its
relative variables still use the original two angular momenta. -/
theorem coefficient_centre_plateau (c : Constants) {q : ℕ} (hq : 0 < q) (τ : ℝ)
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    (P : Space3) (hP : ‖P‖ ≤ dilation q * referenceRadius q τ / 2) :
    (c.length ^ 3)⁻¹ * (∫ v : MarkerRelative,
      ‖FlatMarkerPhysical.coefficient c hq τ
        (oneDateMarkerChart.symm (c.length⁻¹ • P, v)) (fun _ => sc)‖ ^ 2) =
      (dilation q ^ 3 * FlatMarkerEnvelope.envelopeMass (referenceRadius q τ))⁻¹ := by
  have hc := markerLength_pos c
  have hd := dilation_pos hq
  have hp : ‖c.length⁻¹ • P‖ ≤ dilation q * referenceRadius q τ / (2 * c.length) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    exact (mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr hc.le)).trans_eq (by ring)
  have hM : 0 < FlatMarkerEnvelope.envelopeMass (referenceRadius q τ) :=
    FlatMarkerEnvelope.envelopeMass_pos (by unfold referenceRadius referenceScale; positivity)
  have hSpin : (fun _ : Fin 3 => sc) = QG.Scalar.Binding.vacancyScalarSpin 3 := rfl
  simp only [FlatMarkerPhysical.coefficient, FlatMarkerPhysical.physical,
    QG.Scalar.Binding.vacancyScalarSector, ite_eq_left hSpin, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [copyTrue_centre_plateau c hq τ hw _ hp, profileLength]
  field_simp [hc.ne', hd.ne', hM.ne']

end QG.Scalar.Microscopic.FlatMarkerMarginal
