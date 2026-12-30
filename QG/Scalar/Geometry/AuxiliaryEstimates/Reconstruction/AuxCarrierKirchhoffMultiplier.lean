import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierKirchhoff
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderFreeWave
import QG.Scalar.Measurements.Area.Modular.AreaFlux

/-! The normalized spherical Kirchhoff measure and its exact plane-wave multiplier. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel
open scoped ENNReal InnerProductSpace Pointwise

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRadialDirection measurable_carrierRadialDirection from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierKirchhoff
open private plane sphereMoment radialPlane dipole_monopole_radial_sin from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private waveSine mul_waveSine from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderFreeWave

private theorem carrierRadialCone_ae (s : Set Space3) :
    (carrierRadialDirection ⁻¹' s ∩ ball 0 1) =ᵐ[(volume : Measure Space3)]
      Ioo (0 : ℝ) 1 • ((Subtype.val : Angle → Space3) '' (Subtype.val ⁻¹' s)) := by
  have hzero : ∀ᵐ x ∂(volume : Measure Space3), x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hzero] with x hx
  change (carrierRadialDirection x ∈ s ∧ x ∈ ball 0 1) = (x ∈ _)
  rw [eq_iff_iff]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖carrierRadialDirection x‖ = 1 := by
    rw [carrierRadialDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  constructor
  · rintro ⟨hs, hb⟩
    let u : Angle := ⟨carrierRadialDirection x, mem_sphere_zero_iff_norm.mpr hu⟩
    exact Set.mem_smul.mpr ⟨‖x‖, ⟨hn, by simpa [mem_ball, dist_zero_right] using hb⟩,
      u.val, ⟨u, hs, rfl⟩, smul_inv_smul₀ hn.ne' x⟩
  · intro hc
    obtain ⟨ρ, hρ, _, ⟨u, huS, rfl⟩, rfl⟩ := Set.mem_smul.mp hc
    have hnorm : ‖ρ • (u : Space3)‖ = ρ := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp u.property,
        Real.norm_of_nonneg hρ.1.le, mul_one]
    constructor
    · simpa only [carrierRadialDirection, hnorm, inv_smul_smul₀ hρ.1.ne', mem_preimage] using huS
    · simpa only [mem_ball, dist_zero_right, hnorm] using hρ.2

/-- Radial projection of normalized unit-ball Lebesgue measure gives the
pushforward of the probability normalization of the unit-sphere area. -/
theorem carrierKirchhoffSphere_eq_solid :
    carrierKirchhoffSphere = (solid univ)⁻¹ • solid.map (Subtype.val : Angle → Space3) := by
  ext s hs
  have hd : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  rw [carrierKirchhoffSphere, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply measurable_carrierRadialDirection hs,
    Measure.restrict_apply (measurable_carrierRadialDirection hs), Measure.restrict_apply_univ,
    Measure.map_apply measurable_subtype_coe hs, solid, Measure.toSphere_apply_univ,
    Measure.toSphere_apply' _ (measurable_subtype_coe hs), hd,
    measure_congr (carrierRadialCone_ae s)]
  push_cast
  simp only [smul_eq_mul]
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    mul_right_comm ((3 : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private theorem carrierKirchhoff_integral_eq_solid (f : Space3 → ℂ) (hf : Continuous f) :
    (∫ ω, f ω ∂carrierKirchhoffSphere) =
      (solid.real univ : ℂ)⁻¹ * ∫ ω : Angle, f ω.val ∂solid := by
  rw [carrierKirchhoffSphere_eq_solid, integral_smul_measure,
    integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
    ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv, measureReal_def]

/-- The signed Kirchhoff kernel has the exact sine propagator for the
physical shifted frequency, with continuous value at zero frequency. -/
theorem carrierKirchhoffSphere_cylinderSineMultiplier (Q r : ℝ) (p : PhaseFrequency) :
    (r : ℂ) * (∫ ω, cis ⟪shiftedFrequency Q p.1 p.2, r • ω⟫_ℝ ∂carrierKirchhoffSphere) =
      cylinderSineMultiplier Q r p := by
  let k := shiftedFrequency Q p.1 p.2
  change (r : ℂ) * (∫ ω, cis ⟪k, r • ω⟫_ℝ ∂carrierKirchhoffSphere) =
    (waveSine ‖k‖ r : ℂ)
  by_cases hk : k = 0
  · let _ : IsProbabilityMeasure carrierKirchhoffSphere := carrierKirchhoffSphere_probability
    simp [hk, cis, waveSine]
  · let m : ℂ := (solid.real univ : ℂ)
    have hm : m ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      change QG.Geometry.angular.real univ ≠ 0
      rw [QG.Geometry.angular_mass]
      positivity
    have hplane : Continuous (fun ω : Space3 => cis ⟪k, r • ω⟫_ℝ) := by
      unfold cis
      fun_prop
    rw [carrierKirchhoff_integral_eq_solid _ hplane]
    have hmoment : (∫ ω : Angle, cis ⟪k, r • ω.val⟫_ℝ ∂solid) = sphereMoment 0 k r := by
      simp only [sphereMoment, pow_zero, one_mul, plane]
    rw [hmoment]
    change (r : ℂ) * (m⁻¹ * sphereMoment 0 k r) = _
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk))
    calc
      _ = m⁻¹ * ((‖k‖ : ℂ) * radialPlane k r) := by
        unfold radialPlane
        ring
      _ = (Real.sin (‖k‖ * r) : ℂ) := by
        rw [dipole_monopole_radial_sin]
        change m⁻¹ * (m * _) = _
        rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
      _ = _ := by rw [← mul_waveSine ‖k‖ r, Complex.ofReal_mul]

/-- In the phase mean the shifted frequency is the ordinary spatial
frequency, independently of the carrier frequency. -/
theorem carrierKirchhoffSphere_cylinderSineMultiplier_mean (Q r : ℝ) (k : Space3) :
    (r : ℂ) * (∫ ω, cis ⟪k, r • ω⟫_ℝ ∂carrierKirchhoffSphere) =
      cylinderSineMultiplier Q r (0, k) := by
  simpa [shiftedFrequency] using carrierKirchhoffSphere_cylinderSineMultiplier Q r (0, k)

end QG.Scalar.Geometry.AuxiliaryPrice
