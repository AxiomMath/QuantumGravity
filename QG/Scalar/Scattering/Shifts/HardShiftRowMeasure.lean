import QG.Scalar.Scattering.Shifts.HardShiftPhysicalSampling
import QG.Scalar.Scattering.Shifts.HardShiftMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The normalized sampling measure in a row of the physical hard shift,
and its exact image in incoming energy and angle. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

local instance hardShiftRowPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

open private measurable_shiftAngular from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

def hardShiftRowWeight (k : Shell 3) (z : Sample) : ℝ :=
  jitter z.1 * angular (ratio k) (direction k) z.2

theorem hardShiftRowWeight_nonneg (k : Shell 3) (z : Sample) :
    0 ≤ hardShiftRowWeight k z :=
  mul_nonneg (hardShift_jitter_nonneg _) (hardShift_angular_nonneg _ _ _)

theorem measurable_hardShiftRowWeight (k : Shell 3) : Measurable (hardShiftRowWeight k) := by
  have hJ : Measurable (fun z : Sample => jitter z.1) :=
    measurable_hardShiftJitter.comp measurable_fst
  let toAngular : Sample → ℝ × Space3 × Angle := fun z => (ratio k, direction k, z.2)
  have hA : Measurable toAngular := by
    unfold toAngular
    exact measurable_const.prodMk (measurable_const.prodMk
      (measurable_snd : Measurable (Prod.snd : Sample → Angle)))
  have hB₀ := measurable_shiftAngular.comp hA
  have hB : Measurable (fun z : Sample => angular (ratio k) (direction k) z.2) := by
    simpa only [Function.comp_def, toAngular] using hB₀
  unfold hardShiftRowWeight
  exact hJ.mul hB

def hardShiftRowMeasure (k : Shell 3) : Measure Sample :=
  sampleMeasure.withDensity (fun z => ENNReal.ofReal (hardShiftRowWeight k z))

theorem hardShiftRowMeasure_probability (k : Shell 3) (hn : ‖direction k‖ = 1) :
    IsProbabilityMeasure (hardShiftRowMeasure k) where
  measure_univ := by
    let n : Angle := ⟨direction k, mem_sphere_zero_iff_norm.mpr hn⟩
    have hA : Measurable (fun a : Angle => ENNReal.ofReal (angular (ratio k) n.val a)) :=
      (measurable_shiftAngular.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal
    rw [hardShiftRowMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold sampleMeasure
    rw [lintegral_prod _ (measurable_hardShiftRowWeight k).ennreal_ofReal.aemeasurable]
    calc
      _ = ∫⁻ b : ℝ, ENNReal.ofReal (jitter b) := by
        apply lintegral_congr
        intro b
        change (∫⁻ a, ENNReal.ofReal (jitter b * angular (ratio k) n.val a) ∂phaseTwo) = _
        simp_rw [ENNReal.ofReal_mul (hardShift_jitter_nonneg b)]
        rw [lintegral_const_mul _ hA, hardShift_angular_lintegral, mul_one]
      _ = 1 := by
        have h := hardShiftEnergyDensity_lintegral 0 (s := 1) zero_lt_one
        simpa [hardShiftEnergyDensity] using h

theorem hardShiftRowMeasure_lintegral (c : Constants) (k : Shell 3) (hk : k 2 ≠ 0)
    (i : Fin 2) {F : Sample → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F ((shifted c k i z.1).1,z.2) ∂hardShiftRowMeasure k) =
      ∫⁻ a : Angle, ∫⁻ t : ℝ, hardShiftEnergyDensity (hardShiftBaseEnergy k i)
        (hardShiftJitterSlope c k) t * ENNReal.ofReal (angular (ratio k) (direction k) a) *
        F (t,a) ∂volume ∂phaseTwo := by
  have ht : Measurable (fun z : Sample => ((shifted c k i z.1).1,z.2)) := by
    simp_rw [hardShift_shiftedEnergy_affine]
    fun_prop
  have hw := (measurable_hardShiftRowWeight k).ennreal_ofReal
  have hm : Measurable (fun z : Sample => F ((shifted c k i z.1).1,z.2)) := hF.comp ht
  rw [hardShiftRowMeasure, lintegral_withDensity_eq_lintegral_mul _ hw hm]
  unfold sampleMeasure
  rw [lintegral_prod_symm' _ (hw.mul hm)]
  apply lintegral_congr
  intro a
  let A := ENNReal.ofReal (angular (ratio k) (direction k) a)
  let G : ℝ → ℝ≥0∞ := fun t => A * F (t,a)
  have hG : Measurable G := measurable_const.mul (hF.comp (measurable_id.prodMk measurable_const))
  calc
    _ = ∫⁻ b : ℝ, ENNReal.ofReal (jitter b) * G (shifted c k i b).1 := by
      apply lintegral_congr
      intro b
      change ENNReal.ofReal (jitter b * angular (ratio k) (direction k) a) * F _ = _
      rw [ENNReal.ofReal_mul (hardShift_jitter_nonneg b), mul_assoc]
    _ = ∫⁻ t : ℝ, hardShiftEnergyDensity (hardShiftBaseEnergy k i)
          (hardShiftJitterSlope c k) t * G t :=
      hardShift_physicalJitter_pushforward c k i hk hG
    _ = _ := lintegral_congr fun t => (mul_assoc _ _ _).symm

/-- Jensen's inequality for the exact row measure, used for the raising
map and for each of its free oscillatory conjugates. -/
theorem hardShiftRowMeasure_integral_sq_le {k : Shell 3} (hn : ‖direction k‖ = 1)
    {f : Sample → ℂ} (hf : AEStronglyMeasurable f (hardShiftRowMeasure k)) :
    ENNReal.ofReal (‖∫ z, f z ∂hardShiftRowMeasure k‖ ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂hardShiftRowMeasure k := by
  let μ := hardShiftRowMeasure k
  let : IsProbabilityMeasure μ := hardShiftRowMeasure_probability k hn
  have hb : ‖∫ z, f z ∂μ‖ₑ ≤ eLpNorm f 2 μ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    · exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    · exact hf
  have h := pow_le_pow_left' hb 2
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at h
  refine h.trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [ENNReal.ofReal_pow (norm_nonneg _)]

end QG.Scalar.Scattering
