import QG.Scalar.Scattering.Shifts.HardShiftRowMeasure

/-! Change from the jitter variable to incoming energy in complex
pairings, retaining the exact sampling density. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

local instance hardShiftComplexRowInstance1 : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

def hardShiftToIncoming (c : Constants) (k : Shell 3) (i : Fin 2) (z : Sample) : Sample :=
  ((shifted c k i z.1).1,z.2)

def hardShiftToJitter (c : Constants) (k : Shell 3) (i : Fin 2) (z : Sample) : Sample :=
  ((z.1 - hardShiftBaseEnergy k i) / hardShiftJitterSlope c k,z.2)

def hardShiftIncomingDensity (c : Constants) (k : Shell 3) (i : Fin 2) (z : Sample) : ℝ≥0∞ :=
  hardShiftEnergyDensity (hardShiftBaseEnergy k i) (hardShiftJitterSlope c k) z.1 *
    ENNReal.ofReal (angular (ratio k) (direction k) z.2)

open private measurable_shiftAngular from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

theorem measurable_hardShiftToIncoming (c : Constants) (k : Shell 3) (i : Fin 2) :
    Measurable (hardShiftToIncoming c k i) := by
  unfold hardShiftToIncoming
  simp_rw [hardShift_shiftedEnergy_affine]
  fun_prop

theorem measurable_hardShiftToJitter (c : Constants) (k : Shell 3) (i : Fin 2) :
    Measurable (hardShiftToJitter c k i) := by
  unfold hardShiftToJitter
  fun_prop

theorem measurable_hardShiftIncomingDensity (c : Constants) (k : Shell 3) (i : Fin 2) :
    Measurable (hardShiftIncomingDensity c k i) := by
  have hD : Measurable (fun z : Sample => (hardShiftBaseEnergy k i,hardShiftJitterSlope c k,z.1)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_fst)
  have hA : Measurable (fun z : Sample => (ratio k,direction k,z.2)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_snd)
  exact (measurable_hardShiftEnergyDensity.comp hD).mul (measurable_shiftAngular.comp hA).ennreal_ofReal

theorem hardShiftToJitter_comp (c : Constants) (k : Shell 3) (hk : k 2 ≠ 0)
    (i : Fin 2) (z : Sample) : hardShiftToJitter c k i (hardShiftToIncoming c k i z) = z := by
  have h₂ : (hardShiftToJitter c k i (hardShiftToIncoming c k i z)).2 = z.2 := rfl
  refine Prod.ext ?_ h₂
  change ((shifted c k i z.1).1 - hardShiftBaseEnergy k i) / hardShiftJitterSlope c k = z.1
  have hs : 0 < hardShiftJitterSlope c k := by
    unfold hardShiftJitterSlope
    apply div_pos (norm_pos_iff.mpr hk)
    unfold logFactor
    positivity
  rw [hardShift_shiftedEnergy_affine, add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne']

theorem hardShiftRowMeasure_map_incoming (c : Constants) (k : Shell 3) (hk : k 2 ≠ 0)
    (i : Fin 2) :
    (hardShiftRowMeasure k).map (hardShiftToIncoming c k i) =
      sampleMeasure.withDensity (hardShiftIncomingDensity c k i) := by
  ext E hE
  let F : Sample → ℝ≥0∞ := E.indicator 1
  have hF : Measurable F := measurable_const.indicator hE
  have hm := measurable_hardShiftToIncoming c k i
  have hd := measurable_hardShiftIncomingDensity c k i
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE]
  change (∫⁻ z, F z ∂(hardShiftRowMeasure k).map (hardShiftToIncoming c k i)) =
    ∫⁻ z, F z ∂sampleMeasure.withDensity (hardShiftIncomingDensity c k i)
  rw [lintegral_map hF hm, lintegral_withDensity_eq_lintegral_mul _ hd hF]
  unfold sampleMeasure
  rw [lintegral_prod_symm' _ (hd.mul hF)]
  exact hardShiftRowMeasure_lintegral c k hk i hF

theorem hardShiftRowMeasure_integral_incoming (c : Constants) (k : Shell 3) (hk : k 2 ≠ 0)
    (i : Fin 2) {f : Sample → ℂ} (hf : Measurable f) :
    (∫ z, f z ∂hardShiftRowMeasure k) =
      ∫ z, f (hardShiftToJitter c k i z)
        ∂sampleMeasure.withDensity (hardShiftIncomingDensity c k i) := by
  rw [← hardShiftRowMeasure_map_incoming c k hk i]
  have hm : AEMeasurable (hardShiftToIncoming c k i) (hardShiftRowMeasure k) :=
    (measurable_hardShiftToIncoming c k i).aemeasurable
  have he := integral_map (μ := hardShiftRowMeasure k) hm
    (hf.comp (measurable_hardShiftToJitter c k i)).aestronglyMeasurable
  simpa only [Function.comp_def, hardShiftToJitter_comp c k hk i] using he.symm

end QG.Scalar.Scattering
