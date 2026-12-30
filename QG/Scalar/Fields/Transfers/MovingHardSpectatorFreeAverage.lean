import QG.Scalar.Fields.Transfers.MovingHardSpectatorProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The separated cutoff preserves free escape after averaging all its
translations, provided each translated incoming row escapes. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

open private hardSpectatorAverage_integrable from QG.Scalar.Fields.Transfers.MovingHardSpectatorAverage
open private hardSpectatorAllTransfer_measurable hardSpectatorListDensity_integrable
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorProduct

variable {a l : ℕ} {X : Type*} [MeasurableSpace X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- A bounded row may be passed through the complete spectator Fourier
average on the original labelled carrier. The same integrable majorant
works at both time ends, retaining the density and its atoms. -/
theorem hardSpectatorAverage_decayOnFree {ρ : Measure X} {w : X → ℂ}
    {Q : X → Shell l} (hQ : Measurable Q) (hw : Integrable w ρ)
    (A : HardSpectatorL2 a l →L[ℂ] Y) (u : ℝ → HardSpectatorL2 a l)
    {B : ℝ} (hB : ∀ t, ‖u t‖ ≤ B)
    (hdecay : ∀ᵐ q ∂ρ, w q ≠ 0 →
      Tendsto (fun t => A (hardSpectatorTranslate a (Q q) (u t))) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => A (hardSpectatorAverage hQ hw (u t))) (cocompact ℝ) (𝓝 0) := by
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  simp only [hardSpectatorAverage_apply]
  simp_rw [← A.integral_comp_comm (hardSpectatorAverage_integrable hQ hw (u _)), map_smul]
  conv_rhs => rw [← integral_zero X Y (μ := ρ)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q => ‖w q‖ * (‖A‖ * B)) ?_ ?_ (hw.norm.mul_const _) ?_
  · exact Eventually.of_forall fun t => by
      exact hw.aestronglyMeasurable.smul
        (A.continuous.comp_aestronglyMeasurable
          ((continuous_hardSpectatorTranslate a (u t)).comp_aestronglyMeasurable
            hQ.aestronglyMeasurable))
  · exact Eventually.of_forall fun t => Eventually.of_forall fun q => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        ((A.le_opNorm _).trans (by
          rw [LinearIsometry.norm_map]
          exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg A))) (norm_nonneg _)
  · filter_upwards [hdecay] with q hq
    by_cases hwq : w q = 0
    · simp [hwq]
    · simpa only [smul_zero] using (hq hwq).const_smul (w q)

/-- The actual signed spectator product, with atoms retained in each
label, can be placed before any bounded row with translated free escape. -/
theorem hardSpectatorSeparatedProduct_decayOnFree (r : ℝ)
    (A : HardSpectatorL2 a l →L[ℂ] Y) (u : ℝ → HardSpectatorL2 a l)
    {B : ℝ} (hB : ∀ t, ‖u t‖ ≤ B)
    (hdecay : ∀ q : Shell l, Tendsto (fun t => A (hardSpectatorTranslate a q (u t)))
      (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => A (hardSpectatorSeparatedProduct a l r (u t))) (cocompact ℝ) (𝓝 0) :=
  hardSpectatorAverage_decayOnFree (hardSpectatorAllTransfer_measurable r)
    (hardSpectatorListDensity_integrable l r) A u hB
    (Eventually.of_forall fun _ _ => hdecay _)

end QG.Scalar.Fields
