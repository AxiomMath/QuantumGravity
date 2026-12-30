import QG.Scalar.Scattering.PhaseSpace.MeasureScale
import QG.Scalar.Scattering.Radial.OccupationSpectralDisintegration
import QG.Scalar.Scattering.SoftLimits.Packets.SoftTesting

/-! The occupation spectral measure under the marked anisotropic dilation
and the isotropic dilation of a hard pair. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private softDilation map_softDilation_symm from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation
open private onShell_softDilation from QG.Scalar.Scattering.SoftLimits.Packets.SoftTesting

private theorem occupationSpectral_dilation (n : ℕ) (E : Shell (2 + n) ≃ᵐ Shell (2 + n))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMap : (volume : Measure (Shell (2 + n))).map E = ENNReal.ofReal A • volume)
    (hShell : ∀ k, onShell (E.symm k) = B * onShell k)
    (P : Set (Shell (2 + n))) (hP : MeasurableSet P) (F : Shell (2 + n) → ℝ≥0∞) :
    (∫⁻ k in P, F (E k) ∂occupationSpectralMeasure n) =
      ENNReal.ofReal (A * B) * ∫⁻ k in E '' P, F k ∂occupationSpectralMeasure n := by
  let W (k : Shell (2 + n)) := ENNReal.ofReal ((2 * Real.pi) ^ 4 * onShell k)
  let G (k : Shell (2 + n)) := W (E.symm k) * F k
  have hW : Measurable W := by unfold W onShell legMeasure; fun_prop
  have hIntegral (S : Set (Shell (2 + n))) (hS : MeasurableSet S)
      (J : Shell (2 + n) → ℝ≥0∞) :
      (∫⁻ k in S, J k ∂occupationSpectralMeasure n) = ∫⁻ k in S, W k * J k :=
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume hW J hS
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
  have hImage : MeasurableSet (E '' P) := E.measurableEmbedding.measurableSet_image.2 hP
  have hMapP : ((volume : Measure (Shell (2 + n))).restrict P).map E =
      ENNReal.ofReal A • (volume : Measure (Shell (2 + n))).restrict (E '' P) := by
    calc
      _ = ((volume : Measure (Shell (2 + n))).map E).restrict (E '' P) := by
        rw [E.restrict_map, E.injective.preimage_image]
      _ = _ := by rw [hMap, Measure.restrict_smul]
  have hG (k : Shell (2 + n)) : G k = ENNReal.ofReal B * (W k * F k) := by
    unfold G W
    rw [hShell, ← mul_left_comm, ENNReal.ofReal_mul hB, mul_assoc]
  calc
    _ = ∫⁻ k in P, W k * F (E k) := hIntegral P hP _
    _ = ∫⁻ k, G k ∂((volume : Measure (Shell (2 + n))).restrict P).map E := by
      rw [lintegral_map_equiv G E]
      simp only [G, E.symm_apply_apply]
    _ = ENNReal.ofReal A * ∫⁻ k in E '' P, G k := by
      rw [hMapP, lintegral_smul_measure, smul_eq_mul]
    _ = _ := by
      simp_rw [hG, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul hA]
      rw [hIntegral _ hImage]

/-- The norm square of the divided section on the hard-hard-soft band. -/
theorem softOccupation_divided {a : ℝ} (ha : 0 < a) (P : Set (Shell 3))
    (hP : MeasurableSet P) (w : Shell 3 → ℂ) :
    let E := softDilation ha
    (∫⁻ k in P, ENNReal.ofReal (‖(a : ℂ) ^ 7 * w (E k)‖ ^ 2) ∂occupationSpectralMeasure 1) =
      ENNReal.ofReal ((a ^ 2)⁻¹) *
        ∫⁻ k in E '' P, ENNReal.ofReal (‖w k‖ ^ 2) ∂occupationSpectralMeasure 1 := by
  let E := softDilation ha
  let F (k : Shell 3) := ENNReal.ofReal (‖w k‖ ^ 2)
  have hMap : (volume : Measure (Shell 3)).map E = ENNReal.ofReal ((a ^ 24)⁻¹) • volume := by
    rw [E.map_apply_eq_iff_map_symm_apply_eq,
      Measure.map_smul _ E.symm.measurable.aemeasurable,
      show (volume : Measure (Shell 3)).map E.symm = _ from map_softDilation_symm ha,
      smul_smul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (a ^ 24)⁻¹),
      inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), ENNReal.ofReal_one, one_smul]
  have hShell (k : Shell 3) : onShell (E.symm k) = a ^ 8 * onShell k := by
    have h := onShell_softDilation ha (E.symm k)
    change onShell (E (E.symm k)) = _ at h
    rw [E.apply_symm_apply] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
  have hF (k : Shell 3) :
      ENNReal.ofReal (‖(a : ℂ) ^ 7 * w (E k)‖ ^ 2) = ENNReal.ofReal (a ^ 14) * F (E k) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_pow, ← pow_mul,
      ENNReal.ofReal_mul (by positivity)]
  change (∫⁻ k in P, ENNReal.ofReal (‖(a : ℂ) ^ 7 * w (E k)‖ ^ 2)
    ∂occupationSpectralMeasure 1) = ENNReal.ofReal ((a ^ 2)⁻¹) *
      ∫⁻ k in E '' P, F k ∂occupationSpectralMeasure 1
  simp_rw [hF, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [occupationSpectral_dilation 1 E (by positivity) (by positivity) hMap hShell P hP F,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ 14)]
  congr 2
  field_simp [ha.ne']

/-- The two-leg invariant packet normalization preserves the full
occupation spectral norm square. -/
theorem softOccupation_pair_rescale {a : ℝ} (ha : 0 < a) (w : Shell 2 → ℂ) :
    (∫⁻ k, ENNReal.ofReal (‖((a ^ 2)⁻¹ : ℝ) * w (a⁻¹ • k)‖ ^ 2)
      ∂occupationSpectralMeasure 0) =
      ∫⁻ k, ENNReal.ofReal (‖w k‖ ^ 2) ∂occupationSpectralMeasure 0 := by
  let E : Shell 2 ≃ᵐ Shell 2 := MeasurableEquiv.smul₀ a⁻¹ (inv_ne_zero ha.ne')
  let F (k : Shell 2) := ENNReal.ofReal (‖w k‖ ^ 2)
  have hDim : Module.finrank ℝ (Shell 2) = 6 := by
    simp [Shell, Module.finrank_pi_fintype]
  have hMap : (volume : Measure (Shell 2)).map E = ENNReal.ofReal (a ^ 6) • volume := by
    rw [MeasurableEquiv.coe_smul₀, Measure.map_addHaar_smul volume (inv_ne_zero ha.ne'),
      hDim, inv_pow, inv_inv, abs_of_nonneg (pow_nonneg ha.le _)]
  have hShell (k : Shell 2) : onShell (E.symm k) = (a ^ 2)⁻¹ * onShell k := by
    simp only [E, MeasurableEquiv.symm_smul₀, MeasurableEquiv.coe_smul₀, inv_inv, onShell_dilate a ha]
  have hF (k : Shell 2) :
      ENNReal.ofReal (‖((a ^ 2)⁻¹ : ℝ) * w (E k)‖ ^ 2) =
        ENNReal.ofReal ((a ^ 4)⁻¹) * F (E k) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      inv_pow, ← pow_mul, ENNReal.ofReal_mul (by positivity)]
  have h := occupationSpectral_dilation 0 E (by positivity) (by positivity) hMap hShell
    univ MeasurableSet.univ F
  simp only [Measure.restrict_univ, Set.image_univ, Set.range_eq_univ.mpr E.surjective] at h
  change (∫⁻ k, ENNReal.ofReal (‖((a ^ 2)⁻¹ : ℝ) * w (E k)‖ ^ 2)
    ∂occupationSpectralMeasure 0) = ∫⁻ k, F k ∂occupationSpectralMeasure 0
  simp_rw [hF, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (a ^ 4)⁻¹),
    show (a ^ 4)⁻¹ * (a ^ 6 * (a ^ 2)⁻¹) = 1 by field_simp [ha.ne'],
    ENNReal.ofReal_one, one_mul]

end QG.Scalar.Scattering
