import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationOrbit
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeNormalizerJets

/-! The uncompressed orbit identity on a neighborhood of the fitted label. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule)

variable {s : Schedule} {j : ℕ}

private abbrev E (s : Schedule) (j : ℕ) := SignedFreeNativeEnergy (s.band j)

/-- The stagewise translation identity of the raw numerator and strict
headroom at the base label make the uncompressed orbit identity valid
on a neighborhood. This suffices for the full Fréchet derivative. -/
theorem physicalTrace_nativeLocalizedCorrection_orbit_germ
    (S : Stage s j) (hb : 0 ≤ s.band j) (χ : ℝ → ℝ) (F H : E s j → ℝ)
    {δ R : ℝ} (hδ : 0 < δ) {z : E s j}
    (hz : ‖z‖ < R) (hD : 2 * δ < physicalTraceNativeNormalizer S z)
    (hJ : ∀ y w, physicalTraceNativeCorrection hb χ F H
      (physicalTrace_translateNativeEnergy (s.band j) y w) = physicalTraceNativeCorrection hb χ F H w) :
    let U := physicalTraceNativeLocalizedCorrection S hb χ F H δ R
    (fun w => ∫ y : Space3, physicalTrace_installedExteriorWeight S w y *
      U (physicalTrace_translateNativeEnergy (s.band j) y w)) =ᶠ[𝓝 z]
      physicalTraceNativeCorrection hb χ F H := by
  intro U
  have hR : 0 < R := (norm_nonneg _).trans_lt hz
  have hCont := (physicalTrace_nativeNormalizer_contDiff S).continuous
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz,
    (isOpen_lt continuous_const hCont).mem_nhds hD] with w hw hDw
  exact physicalTrace_nativeLocalizedCorrection_orbit S hb χ F H hδ hR hw.le hDw.le (fun y => hJ y w)

end QG.Scalar.Fields
