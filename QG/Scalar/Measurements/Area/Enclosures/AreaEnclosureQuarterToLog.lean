import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureResolventLog
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureQuarterCore
import QG.Spectral.Core

/-! A bound on a graph core for the relative quarter power suffices
for the full logarithmic cost. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

variable {H : Hilbert}

private theorem squareSymbol_measurable : Measurable (fun k : ℝ => k^2) := by fun_prop

private theorem sqrtSymbol_measurable : Measurable Real.sqrt := Real.continuous_sqrt.measurable

private theorem rootMarginal_nonnegative (A : Spectrum H) :
    Spectrum.nonnegative ((marginal A sqrtSymbol_measurable).spectral) := by
  have h : Real.sqrt ⁻¹' Iio (0 : ℝ) = ∅ := by ext x; simp [not_lt.mpr (Real.sqrt_nonneg x)]
  change A.P (Real.sqrt ⁻¹' Iio (0 : ℝ)) = 0
  rw [h]
  ext v
  simpa only [zero_apply] using (lawZero _ MeasurableSet.empty v).mp measure_empty

private theorem squareMarginal_nonnegative (B : Spectrum H) :
    Spectrum.nonnegative ((marginal B squareSymbol_measurable).spectral) := by
  have h : (fun k : ℝ => k^2) ⁻¹' Iio (0 : ℝ) = ∅ := by ext x; simp [not_lt.mpr (sq_nonneg x)]
  change B.P ((fun k : ℝ => k^2) ⁻¹' Iio (0 : ℝ)) = 0
  rw [h]
  ext v
  simpa only [zero_apply] using (lawZero _ MeasurableSet.empty v).mp measure_empty

/-- On the full original Fock carrier the logarithmic cost of the
relative operator is controlled by twice the logarithmic cost of the
square of the positive majorant. The comparison needs only its core. -/
theorem areaDualForm_log_cost_of_quarter_core (A B : Spectrum H)
    (hA : A.nonnegative) (hB : B.nonnegative) {E : Submodule ℂ H.E} (hc : IsGraphCore B.operator (E : Set H.E))
    (hq : ∀ x ∈ E, ∀ y, Graph B.operator x y →
      ∃ z, Graph (A.mult commutantQuarterSymbol) x z ∧ ‖z‖ ≤ ‖y‖)
    (b : H.E) :
    (∫⁻ k, ENNReal.ofReal (Real.log (1+k)) ∂A.law b) ≤
      2 * ∫⁻ k, ENNReal.ofReal (Real.log (1+k^2)) ∂B.law b := by
  let A' : Spectrum H := (marginal A sqrtSymbol_measurable).spectral
  let B' : Spectrum H := (marginal B squareSymbol_measurable).spectral
  have hA' (x z : H.E) : Graph A'.root x z ↔ Graph (A.mult commutantQuarterSymbol) x z :=
    marginalGraph A sqrtSymbol_measurable radMeas x z
  have hB' (x y : H.E) : Graph B'.root x y ↔ Graph B.operator x y := by
    change Graph ((marginal B squareSymbol_measurable).spectral.mult rad) x y ↔ _
    rw [marginalGraph B squareSymbol_measurable radMeas]
    refine graphCongr B (radMeas.comp squareSymbol_measurable) freqMeas ?_
    filter_upwards [positiveAE hB x] with k hk
    change (Real.sqrt (k^2) : ℂ) = (k : ℂ)
    rw [Real.sqrt_sq hk]
  have he : ∀ x y, Graph B'.root x y → ∃ z, Graph A'.root x z ∧ ‖z‖ ≤ ‖y‖ := by
    intro x y hy
    have step := extendGraphBound hc (T := A.mult commutantQuarterSymbol)
      (multClosed A (show Measurable commutantQuarterSymbol by unfold commutantQuarterSymbol; fun_prop))
      (1 : Op H) zero_le_one (fun v hv w hw => by
        simpa only [one_apply_eq_self, one_mul] using hq v hv w hw) ((hB' _ _).mp hy)
    simpa only [one_apply_eq_self, one_mul, ← hA' x] using step
  have hlog := areaDualForm_log_cost_le A' B'
    (rootMarginal_nonnegative A) (squareMarginal_nonnegative B) he b
  have hreadA : A'.law b = (A.law b).map Real.sqrt := rfl
  have hreadB : B'.law b = (B.law b).map (fun k => k^2) := rfl
  have hmeas : Measurable (fun k : ℝ => ENNReal.ofReal (Real.log (1+k))) := by fun_prop
  rw [hreadA, hreadB, lintegral_map hmeas sqrtSymbol_measurable,
    lintegral_map hmeas squareSymbol_measurable] at hlog
  calc
    _ ≤ ∫⁻ k, ENNReal.ofReal (2 * Real.log (1+Real.sqrt k)) ∂A.law b := by
      apply lintegral_mono_ae
      filter_upwards [positiveAE hA b] with k hk
      have h0 : 0 < 1 + Real.sqrt k := by positivity
      have h1 : (1+k) ≤ (1+Real.sqrt k)^2 := by
        nlinarith [Real.sq_sqrt hk, Real.sqrt_nonneg k]
      apply ENNReal.ofReal_le_ofReal
      have h := Real.log_le_log (by positivity : 0 < 1+k) h1
      simpa only [Real.log_pow, Nat.cast_ofNat] using h
    _ = 2 * ∫⁻ k, ENNReal.ofReal (Real.log (1+Real.sqrt k)) ∂A.law b := by
      simp_rw [ENNReal.ofReal_mul zero_le_two]
      rw [lintegral_const_mul _ (show Measurable (fun k : ℝ =>
        ENNReal.ofReal (Real.log (1+Real.sqrt k))) by fun_prop)]
      norm_num
    _ ≤ _ := mul_le_mul' le_rfl hlog

end QG.Scalar.Laboratory.Enlargement
