import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasured
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable
import QG.Boson.LabelBounds

/-! The angular multiplier for the physical cone defect. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private angularDensityEnergy angularDensityIntegrand_integrable
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasured

set_option autoImplicit false

/-- The normalized chord from the reference direction to the momentum direction. -/
def highConeAngle (ν k : Space3) : ℝ := ‖ν - ‖k‖⁻¹ • k‖ / Real.sqrt 2

theorem high_cone_angle_measurable (ν : Space3) : Measurable (highConeAngle ν) := by
  unfold highConeAngle
  fun_prop

theorem high_cone_angle_abs_le {ν : Space3} (hν : ‖ν‖ = 1) (k : Space3) :
    |highConeAngle ν k| ≤ 2 := by
  change |‖ν - unitDirection k‖ / Real.sqrt 2| ≤ 2
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  calc
    _ ≤ ‖ν - unitDirection k‖ :=
      div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))
    _ ≤ ‖ν‖ + ‖unitDirection k‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [hν]; linarith [norm_unitDirection_le_one k]

private theorem high_cone_norm_smul_direction (k : Space3) : ‖k‖ • unitDirection k = k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [unitDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk), one_smul]

private theorem high_cone_direction_norm {k : Space3} (hk : k ≠ 0) : ‖unitDirection k‖ = 1 := by
  rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]

/-- A lower bound on the input radius suffices even at arbitrary output momentum. -/
theorem high_cone_angle_lipschitz (ν p k : Space3) {d : ℝ} (hd : 0 < d) (hdk : d ≤ ‖k‖) :
    |highConeAngle ν p - highConeAngle ν k| ≤ (2 / d) * ‖k - p‖ := by
  have he : ‖k‖ • (unitDirection p - unitDirection k) =
      (‖k‖ - ‖p‖) • unitDirection p + (p - k) := by
    rw [smul_sub, sub_smul, high_cone_norm_smul_direction k, high_cone_norm_smul_direction p]
    abel
  have hscaled : ‖k‖ * ‖unitDirection p - unitDirection k‖ ≤ 2 * ‖k - p‖ := by
    calc
      _ = ‖‖k‖ • (unitDirection p - unitDirection k)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ ‖(‖k‖ - ‖p‖) • unitDirection p‖ + ‖p - k‖ := by rw [he]; exact norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, norm_sub_rev p k, two_mul]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _)
          (norm_unitDirection_le_one p)).trans (abs_norm_sub_norm_le k p)) le_rfl
  have hdir : ‖unitDirection p - unitDirection k‖ ≤ (2 / d) * ‖k - p‖ := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).2
    rw [mul_comm _ d]
    exact (mul_le_mul_of_nonneg_right hdk (norm_nonneg _)).trans hscaled
  have hdiff := abs_norm_sub_norm_le (ν - unitDirection p) (ν - unitDirection k)
  rw [show ν - unitDirection p - (ν - unitDirection k) = unitDirection k - unitDirection p by
    abel, norm_sub_rev (unitDirection k) (unitDirection p)] at hdiff
  change |‖ν - unitDirection p‖ / Real.sqrt 2 - ‖ν - unitDirection k‖ / Real.sqrt 2| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans (hdiff.trans hdir)

theorem high_cone_angle_valid {ν : Space3} (hν : ‖ν‖ = 1) {f : Amp} (hf : Amplitude f) :
    Amplitude (weightAmp (highConeAngle ν) f) := by
  refine ⟨fun i => ?_, hf.2.mono fun k hk => screen_smul (highConeAngle ν k : ℂ) hk⟩
  have hm := Complex.continuous_ofReal.measurable.comp (high_cone_angle_measurable ν)
  refine ((hf.1 i).const_smul (2 : ℂ)).mono
    (hm.aestronglyMeasurable.smul (hf.1 i).aestronglyMeasurable) (.of_forall fun k => ?_)
  change ‖(highConeAngle ν k : ℂ) • f k i‖ ≤ ‖(2 : ℂ) • f k i‖
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_right (high_cone_angle_abs_le hν k) (norm_nonneg _)

private theorem high_cone_angle_sq {ν k : Space3} (hν : ‖ν‖ = 1) (hk : k ≠ 0) :
    highConeAngle ν k ^ 2 = 1 - ⟪ν, unitDirection k⟫_ℝ := by
  change (‖ν - unitDirection k‖ / Real.sqrt 2) ^ 2 = _
  rw [div_pow, Real.sq_sqrt (by norm_num), norm_sub_sq_real, hν, high_cone_direction_norm hk]
  ring

/-- The angularly weighted energy is the energy less the flux in the reference direction. -/
theorem high_cone_angle_norm_sq {ν : Space3} (hν : ‖ν‖ = 1) {f : Amp} (hf : Amplitude f) :
    normAmp (weightAmp (highConeAngle ν) f) ^ 2 = normAmp f ^ 2 - ⟪ν, flux f⟫_ℝ := by
  let P (k : Space3) := (ScalarModel.sq f k / ‖k‖) • k
  let I : Space3 →L[ℝ] ℝ := innerSL ℝ ν
  have hρ : Integrable (ScalarModel.sq f) volume :=
    integrable_finsetSum _ fun i _ => (hf.1 i).norm.integrable_sq
  have hP : Integrable P volume := angularDensityIntegrand_integrable hρ
  have hI : Integrable (fun k => I (P k)) volume := I.integrable_comp hP
  rw [← trialOrderedDensityEnergy_eq (high_cone_angle_valid hν hf)]
  change (∫ k, ScalarModel.sq (weightAmp (highConeAngle ν) f) k) = _
  calc
    _ = ∫ k, ScalarModel.sq f k - I (P k) := by
      apply integral_congr_ae
      filter_upwards [(volume : Measure Space3).ae_ne (0 : Space3)] with k hk
      have hsq : ScalarModel.sq (weightAmp (highConeAngle ν) f) k =
          highConeAngle ν k ^ 2 * ScalarModel.sq f k := by
        simp only [ScalarModel.sq, weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
      rw [hsq, high_cone_angle_sq hν hk]
      simp only [I, P, innerSL_apply_apply, real_inner_smul_right, unitDirection, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [integral_sub hρ hI, I.integral_comp_comm hP]
      exact congrArg (fun x : ℝ => x - ⟪ν, flux f⟫_ℝ) (trialOrderedDensityEnergy_eq hf)

theorem high_cone_angle_defect_le {ν : Space3} (hν : ‖ν‖ = 1) {f : Amp} (hf : Amplitude f) :
    trialOrderedPhysicalDefect f ≤ normAmp (weightAmp (highConeAngle ν) f) ^ 2 := by
  rw [trialOrderedPhysicalDefect, high_cone_angle_norm_sq hν hf]
  exact sub_le_sub_left (by simpa only [hν, one_mul] using real_inner_le_norm ν (flux f)) _

/-- A direction parallel to a nonzero flux attains the defect. At zero flux any unit direction does. -/
theorem high_cone_angle_attains_defect {f : Amp} (hf : Amplitude f) :
    ∃ ν : Space3, ‖ν‖ = 1 ∧ trialOrderedPhysicalDefect f =
      normAmp (weightAmp (highConeAngle ν) f) ^ 2 := by
  by_cases hflux : flux f = 0
  · let ν : Space3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have hν : ‖ν‖ = 1 := by simp [ν]
    refine ⟨ν, hν, ?_⟩
    rw [trialOrderedPhysicalDefect, high_cone_angle_norm_sq hν hf, hflux, norm_zero, inner_zero_right]
  · let ν := unitDirection (flux f)
    have hν : ‖ν‖ = 1 := high_cone_direction_norm hflux
    have hpair : ⟪ν, flux f⟫_ℝ = ‖flux f‖ := by
      rw [show ν = ‖flux f‖⁻¹ • flux f from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq,
        pow_two, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hflux), one_mul]
    refine ⟨ν, hν, ?_⟩
    rw [trialOrderedPhysicalDefect, high_cone_angle_norm_sq hν hf, hpair]

end QG.Scalar.Fields
