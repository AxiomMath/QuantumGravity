import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigCoefficient

/-! Principal and lower-order readings on the time-zero conformal slice. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry Matrix Set

open private configurationRate from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigAction
open private rimPair rimRateForm_apply from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet
open private rimConfigBase rimAuxDirection rimConfigDirection rimConfigLocal
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigRead
open private rimRatePrincipal from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The crossed gradient is the entire difference between the rate/rate
part of the configuration diagonal and its weighted squared gradient. -/
theorem rimShell_configurationPrincipal_read (c : Constants) (y : Amp) (a : Aux)
    (q : TT) (x : Space3) {ψ : ℝ} (hψ : 0 < ψ)
    (hH : (baseDensityValues c y a x).metric = ψ^4 • (1 : Mat3)) :
    rimRatePrincipal c (rimConfigBase c y a x)
        (rimConfigDirection c q x) (rimConfigDirection c q x) =
      (1+a.2.1 x) / ψ^6 * (tensorGradient q x - 2 * tensorCrossGradient q x) := by
  change
    rimPair c (baseDensityValues c y a x).coords (configurationRate c q x).entry
          (configurationRate c q x).entry +
      rimPair c (baseDensityValues c y a x).coords (configurationRate c q x).entry
          (configurationRate c q x).entry = _
  simp only [rimRateForm_apply, ← two_mul]
  exact rimShell_configurationPrincipal c q x _ hψ hH

/-- On this slice the pointwise mixed Hessian contains only the terms in
which at least one varied field is undifferentiated. -/
theorem rimShell_configurationMixed_read (c : Constants) (y : Amp) (a β : Aux)
    (q : TT) (x : Space3) {ψ : ℝ} (hψ : 0 < ψ)
    (hH : (baseDensityValues c y a x).metric = ψ^4 • (1 : Mat3))
    (hShift : (baseDensityValues c y a x).shift = 0) :
    rimRatePrincipal c (rimConfigBase c y a x)
        (rimAuxDirection β x) (rimConfigDirection c q x) = 0 := by
  change rimPair c (baseDensityValues c y a x).coords (densityRatesDirection β x).entry
        (configurationRate c q x).entry +
    rimPair c (baseDensityValues c y a x).coords (configurationRate c q x).entry
        (densityRatesDirection β x).entry = 0
  rw [rimRateForm_apply, rimRateForm_apply, add_comm, ← ratesOfJet_at]
  exact rimShell_configurationMixedRates c q x _ hψ hH hShift (auxiliaryJetAt β x)


end QG.Scalar.Geometry.Dirichlet
