import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairMass
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Equality of restricted norm measures passes to weighted amplitudes. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private orbit_calibration_indicator_norm from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairMass
open private sq_weightAmp from QG.Scalar.Laboratory.Paths.PathLoads

set_option autoImplicit false

/-- Equality of amplitude norms on each measurable subset of the window
implies equality of the order-zero weighted norms on that window. -/
theorem broad_restricted_weight {f g : Amp} {V : Set Space3}
    (hV : MeasurableSet V) (hf : Amplitude f) (hg : Amplitude g)
    (hwf : Amplitude (weightAmp (labelWeight 0) f)) (hwg : Amplitude (weightAmp (labelWeight 0) g))
    (h : ∀ B : Set Space3, MeasurableSet B → B ⊆ V →
      normAmp (B.indicator f) = normAmp (B.indicator g)) :
    normAmp (V.indicator (weightAmp (labelWeight 0) f)) =
      normAmp (V.indicator (weightAmp (labelWeight 0) g)) := by
  let μ : Measure Space3 := volume.restrict V
  have hfi : Integrable (ScalarModel.sq f) μ := (integrable_fibreNormSq hf).integrableOn
  have hgi : Integrable (ScalarModel.sq g) μ := (integrable_fibreNormSq hg).integrableOn
  have hDensity : ScalarModel.sq f =ᵐ[μ] ScalarModel.sq g := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => hfi.integrableOn) (fun _ _ _ => hgi.integrableOn) ?_
    intro B hB _
    change (∫ k, ScalarModel.sq f k ∂((volume : Measure Space3).restrict V).restrict B) =
      ∫ k, ScalarModel.sq g k ∂((volume : Measure Space3).restrict V).restrict B
    rw [Measure.restrict_restrict hB, ← orbit_calibration_indicator_norm hf (hB.inter hV),
      ← orbit_calibration_indicator_norm hg (hB.inter hV), h (B ∩ V) (hB.inter hV) inter_subset_right]
  apply (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  change normAmp (V.indicator (weightAmp (labelWeight 0) f)) ^ 2 =
    normAmp (V.indicator (weightAmp (labelWeight 0) g)) ^ 2
  rw [orbit_calibration_indicator_norm hwf hV, orbit_calibration_indicator_norm hwg hV]
  apply integral_congr_ae
  exact hDensity.mono fun k hk => by simp only [sq_weightAmp, hk]

end QG.Scalar.Dynamics.Radiation
