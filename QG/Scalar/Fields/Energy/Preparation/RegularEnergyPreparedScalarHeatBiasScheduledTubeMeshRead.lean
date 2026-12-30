import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeMeshKernel
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRegistered

/-! Register the original activation reads with polynomial cutoff profiles. -/

noncomputable section

open Metric Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol
  NativeRadialRatio
open QG.Scalar.Integration

def regularHeatScheduled_meshKernelConstant : ℝ :=
  regularHeatScheduledTube_mesh_kernels.choose

theorem regularHeatScheduled_meshKernelConstant_ge_one :
    1 ≤ regularHeatScheduled_meshKernelConstant :=
  regularHeatScheduledTube_mesh_kernels.choose_spec.1

def regularHeatScheduled_meshCutoffPrice (d : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  (a⁻¹ * regularHeatScheduled_meshKernelConstant * ((d : ℝ) + 1) ^ (2 : ℕ)) ^ n

theorem regularHeatScheduled_meshCutoffPrice_nonneg (d : ℕ) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 ≤ regularHeatScheduled_meshCutoffPrice d a n := by
  unfold regularHeatScheduled_meshCutoffPrice
  have h := zero_le_one.trans regularHeatScheduled_meshKernelConstant_ge_one
  positivity

theorem regularHeatScheduled_meshCutoffs {d : ℕ} {a : ℝ} (ha : 0 < a) :
    (∀ K : Set (Fin d → ℂ), IsCompact K →
      regularHeatScheduled_cutoffOn 4 a (regularHeatScheduled_meshCutoffPrice d a) K) ∧
    (∀ K : Set (EuclideanSpace ℂ (Fin d)), IsCompact K →
      regularHeatScheduled_cutoffOn 4 a (regularHeatScheduled_meshCutoffPrice d a) K) := by
  obtain ⟨⟨f, hf, hs, hm, hd⟩, ⟨g, hg, hs', hm', hd'⟩⟩ :=
    regularHeatScheduledTube_mesh_kernels.choose_spec.2 d a ha
  constructor
  · intro K hK
    obtain ⟨χ, hc, hComp, hSupport, hEq, hD⟩ :=
      regularHeatScheduledTube_cutoff_of_kernel hK ha f hf hs hm
    exact ⟨χ, hc 4, hComp, hSupport, hEq, fun n hn x => (hD n x).trans (hd n hn)⟩
  · intro K hK
    obtain ⟨χ, hc, hComp, hSupport, hEq, hD⟩ :=
      regularHeatScheduledTube_cutoff_of_kernel hK ha g hg hs' hm'
    exact ⟨χ, hc 4, hComp, hSupport, hEq, fun n hn x => (hD n x).trans (hd' n hn)⟩

/-- The literal registered stage admits polynomial cutoff profiles at
both scales. The stage's original rows and activation labels are preserved. -/
theorem regularHeatScheduledTube_registeredStage_of_mesh_cutoffs {c : Constants} {x : Realized c}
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
      (H.fourth : ℝ) = regularHeatScheduled_profilePrice S
        (regularHeatScheduled_meshCutoffPrice S.modes.d b)
        (regularHeatScheduled_meshCutoffPrice S.modes.d σ) M D 4 ∧
      H.wide = W.wide ∧ H.taper = W.taper ∧ H.rows = W.rows ∧
      ∀ v ∈ U, H.symbol v = S.localSymbol (amplitude S (projectCoefficients S v)) := by
  intro U V b hU hTube hRatio hM hD
  have hb : 0 < b := div_pos hρ (by positivity)
  obtain ⟨H, hFourth, hRead, hWide, hTaper, hRows⟩ :=
    regularHeatScheduled_registeredStage_onTube_of_profiles S hValid W hU hb hσ
      (regularHeatScheduled_meshCutoffPrice S.modes.d b)
      (regularHeatScheduled_meshCutoffPrice S.modes.d σ) M D
      (regularHeatScheduled_meshCutoffPrice_nonneg _ hb)
      (regularHeatScheduled_meshCutoffPrice_nonneg _ hσ)
      (regularHeatScheduled_meshCutoffs hb).1 ((regularHeatScheduled_meshCutoffs hσ).2 _ hU)
      hM₀ hD₀ hRatio hM (fun n hn p hp => hD n hn p (thickening_subset_cthickening _ _ hp))
  refine ⟨H, hFourth, hWide, hTaper, hRows, fun v hv => hRead v hv ?_⟩
  intro hActive
  have hp : projectCoefficients S v ∈ V := subset_closure ⟨v, ⟨hv, hActive⟩, rfl⟩
  exact hTube _ (self_subset_cthickening (δ := 4 * b) V hp)

end QG.Scalar.Fields
