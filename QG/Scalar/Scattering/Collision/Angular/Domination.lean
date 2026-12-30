import QG.Canonical.Scattering
import Mathlib.MeasureTheory.Integral.Regular

/-! Domination from compactly supported tests and its consequence for pullbacks. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering

/-- Domination on nonnegative continuous compactly supported tests implies domination
of the measures. -/
theorem measure_le_of_compact_tests
    {X : Type} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (ν μ : Measure X) [IsFiniteMeasure ν] [IsLocallyFiniteMeasure μ]
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂ν) ≤ C * ∫ x, f x ∂μ) :
    ν ≤ ENNReal.ofReal C • μ := by
  let η : Measure X := ENNReal.ofReal C • μ
  let : IsLocallyFiniteMeasure η := μ.isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  have hcompact (K : Set X) (hK : IsCompact K) : ν K ≤ η K := by
    rw [hK.measure_eq_biInf_integral_hasCompactSupport η]
    simp only [le_iInf_iff]
    intro f hf hfs hfK hf₀
    have hle : (∫ x, f x ∂ν) ≤ ∫ x, f x ∂η := by
      simpa only [η, integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul] using h f hf hfs hf₀
    exact ((hf.integrable_of_hasCompactSupport (μ := ν) hfs).measure_le_integral
      (Filter.Eventually.of_forall hf₀) (fun x hx => by simp [hfK hx])).trans
        (ENNReal.ofReal_le_ofReal hle)
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [hS.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν S)]
  exact iSup_le fun K => iSup_le fun hKS => iSup_le fun hK =>
    (hcompact K hK).trans (measure_mono hKS)

/-- A dominated pushforward preserves square-integrability under pullback. -/
theorem projection_memLp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure Y) (μ : Measure X) {p : Y → X} (hp : Measurable p) {C : ℝ}
    (hd : ρ.map p ≤ ENNReal.ofReal C • μ) {f : X → ℂ} (hf : MemLp f 2 μ) :
    MemLp (f ∘ p) 2 ρ :=
  (hf.of_measure_le_smul ENNReal.ofReal_ne_top hd).comp_of_map hp.aemeasurable

end QG.Scalar.Scattering
