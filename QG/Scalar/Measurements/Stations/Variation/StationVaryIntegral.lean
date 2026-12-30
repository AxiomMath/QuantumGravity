import Mathlib.MeasureTheory.Integral.Prod
import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit
import QG.Scalar.Measurements.Stations.Variation.StationVaryKernel

/-! The integrated squared cutoff norm on the amplitude graph. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (lower_X weighted_amplitude_of_X)
open private sq_integrable integral_sq from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit

set_option autoImplicit false

theorem stationVary_integral {f : Amp} (hf : X 2 f) :
    let g := fun t : ℝ => normAmp (weightedAmp f (fun p => min 1 (ScalarModel.bracket p ^ 2 / t^2))) ^ 2
    IntegrableOn g (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), g t) = (4/3) * normAmp
        (weightedAmp f (fun p => Real.sqrt (ScalarModel.bracket p))) ^ 2 := by
  intro g
  let ν := volume.restrict (Ioi (0 : ℝ))
  let w (p : Space3) := Real.sqrt (ScalarModel.bracket p)
  let k (p : Space3) (t : ℝ) := min 1 (ScalarModel.bracket p ^ 2 / t^2)
  let F (p : Space3) (t : ℝ) := ScalarModel.sq f p * (k p t)^2
  have hBracket (p : Space3) : 1 ≤ ScalarModel.bracket p :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hPos (p : Space3) : 0 < ScalarModel.bracket p := zero_lt_one.trans_le (hBracket p)
  have hMeas : Measurable ScalarModel.bracket := by
    unfold ScalarModel.bracket
    fun_prop
  have ha : Amplitude f := by
    have hZero : Amplitude (xWeight 0 f) := (lower_X (Nat.zero_le 2) hf).1
    have he : xWeight 0 f = f := by
      funext p
      change (ScalarModel.bracket p ^ (0 : ℕ)) • f p = f p
      rw [pow_zero, one_smul]
    rwa [he] at hZero
  have hCut (t : ℝ) : Amplitude (weightedAmp f (fun p => k p t)) := by
    refine (weighted_amplitude_of_X hf (w := fun p => k p t)
      (measurable_const.min ((hMeas.pow_const 2).div measurable_const)) (B := 1) ?_).1
    intro p
    have hNonneg : 0 ≤ k p t := le_min zero_le_one (div_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [abs_of_nonneg hNonneg, one_mul]
    exact (min_le_left _ _).trans (one_le_pow₀ (hBracket p))
  have hWeight : Amplitude (weightedAmp f w) := by
    refine (weighted_amplitude_of_X hf (w := w) (Real.continuous_sqrt.measurable.comp hMeas)
      (B := 1) ?_).1
    intro p
    rw [abs_of_nonneg (Real.sqrt_nonneg _), one_mul]
    exact (Real.sqrt_le_self_iff.mpr (Or.inr (hBracket p))).trans
      (le_self_pow₀ (hBracket p) (by decide))
  have hSqWeight (u : Space3 → ℝ) (p : Space3) :
      ScalarModel.sq (weightedAmp f u) p = (u p)^2 * ScalarModel.sq f p := by
    unfold ScalarModel.sq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [weightedAmp, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hRow (p : Space3) :
      (∫ t, F p t ∂ν) = (4/3) * ScalarModel.sq (weightedAmp f w) p := by
    change (∫ t in Ioi (0:ℝ), ScalarModel.sq f p * (k p t)^2) = _
    rw [integral_const_mul, (stationVary_kernel (hPos p)).2, hSqWeight, Real.sq_sqrt (hPos p).le]
    ring
  have hF : Integrable (Function.uncurry F) (volume.prod ν) := by
    have hKProd : Measurable (fun q : Space3 × ℝ => (k q.1 q.2)^2) :=
      (measurable_const.min (((hMeas.comp measurable_fst).pow_const 2).div
        (measurable_snd.pow_const 2))).pow_const 2
    refine (integrable_prod_iff ((sq_integrable ha).aestronglyMeasurable.comp_fst.mul
      hKProd.aestronglyMeasurable)).mpr ⟨.of_forall (fun p => ?_), ?_⟩
    · exact (stationVary_kernel (hPos p)).1.const_mul (ScalarModel.sq f p)
    · have hNorm (p : Space3) (t : ℝ) : ‖F p t‖ = F p t :=
        Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
      change Integrable (fun p : Space3 => ∫ t, ‖F p t‖ ∂ν)
      simp only [hNorm, hRow]
      exact (sq_integrable hWeight).const_mul (4/3)
  have hColumn (t : ℝ) : (∫ p, F p t) = g t := by
    change (∫ p, F p t) = normAmp (weightedAmp f (fun p => k p t)) ^ 2
    rw [← integral_sq (hCut t)]
    exact integral_congr_ae (.of_forall fun p => by rw [hSqWeight]; exact mul_comm _ _)
  refine ⟨?_, ?_⟩
  · have hInt : Integrable (fun t => ∫ p, F p t) ν := hF.integral_prod_right
    simpa only [IntegrableOn, ν, hColumn] using hInt
  · change (∫ t, g t ∂ν) = (4/3) * normAmp (weightedAmp f w) ^ 2
    rw [← integral_sq hWeight, ← integral_const_mul]
    simpa only [hColumn, hRow] using (integral_integral_swap hF).symm

end QG.Scalar.Measurements.Stations
