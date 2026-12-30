import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeActivation
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledReadSymbol

/-! The registered heat symbol on the full activation label set. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol
  NativeRadialRatio
open QG.Scalar.Integration

/-- The installed collar and its quantitative fourth-order profile supply a
registered symbol agreeing with the original local symbol throughout the
full activation slab, including the original arbitrary translations. -/
theorem regularHeatScheduledTube_registeredStage {c : Constants} {x : Realized c}
    {F : Sectors x.H} {s : Schedule} {j : ℕ} {J : ℝ} {pair : QG.Canonical.BH.Pair J}
    (P : FittedPath s pair) (S : Stage s j) (hValid : S.valid) (W : ScheduledHeatRows x F S)
    {R₀ ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (M D : ℕ → ℝ) (hM₀ : ∀ n, 0 ≤ M n) (hD₀ : ∀ n, 0 ≤ D n) :
    let U := closure (regularHeatScheduledTubeRaw P S R₀)
    let V := closure (projectCoefficients S '' {v ∈ U |
      S.edge < probePower S.probe (amplitude S (projectCoefficients S v))})
    let b := ρ / (16 * ((S.modes.d : ℝ) + 1))
    IsCompact U →
    (∀ p ∈ cthickening (4 * b) V, amplitude S p ∈ S.tube) →
    ContDiffOn ℝ 4 (ratio S) (thickening (4 * b) V) →
    (∀ n ≤ 4, ∀ p ∈ thickening (4 * b) V,
      ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) →
    (∀ n ≤ 4, ∀ p ∈ cthickening (4 * b) V,
      ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n) →
    ∃ H : RegisteredPreparedHeatStage x F S,
      (H.fourth : ℝ) = regularHeatNativeDerivativePrice S b σ M D 4 ∧
      H.wide = W.wide ∧ H.taper = W.taper ∧ H.rows = W.rows ∧
      ∀ v ∈ U, H.symbol v = S.localSymbol (amplitude S (projectCoefficients S v)) := by
  intro U V b hU hTube hRatio hM hD
  have hb : 0 < b := div_pos hρ (by positivity)
  obtain ⟨H, hFourth, hRead, hWide, hTaper, hRows⟩ :=
    regularHeatScheduled_registeredStage_onTube S hValid W hU hb hσ M D hM₀ hD₀
      hRatio hM (fun n hn p hp => hD n hn p (thickening_subset_cthickening _ _ hp))
  refine ⟨H, hFourth, hWide, hTaper, hRows, fun v hv => hRead v hv ?_⟩
  intro hActive
  have hp : projectCoefficients S v ∈ V := subset_closure ⟨v, ⟨hv, hActive⟩, rfl⟩
  exact hTube _ (self_subset_cthickening (δ := 4 * b) V hp)

end QG.Scalar.Fields
