import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledRegistered
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledGeometry

/-! Common labels for the native and fitted paths on the active dyads. -/

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol
  NativePlaneLocality NativeCoefficientPlacedCover
open QG.Scalar.Integration

open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage

variable {s : Schedule} {j : ℕ}

/-- The unscaled amplitudes associated with the reference and fitted reads. -/
def regularHeatScheduledPath (ref : Bool → ℝ → Amp) (fit : Bool → ℝ → ℝ → Amp)
    (fitted i : Bool) (R t : ℝ) : Amp :=
  if fitted then fit i R t else ref i t

/-- The common compact candidate includes both read paths and every
translation on the original active radius interval of the stage. -/
def regularHeatScheduledLabelSet (S : Stage s j) (R₀ : ℝ) (K : Bool → Set ℝ)
    (ref : Bool → ℝ → Amp) (fit : Bool → ℝ → ℝ → Amp) : Set (MeshSpace S.modes) :=
  closure {w | ∃ R ≥ R₀, active R j ∧ ∃ f i t, t ∈ K i ∧ ∃ x : Space3,
    w = label S.modes (DS.translate x (native R j (regularHeatScheduledPath ref fit f i R t)))}

theorem regularHeatScheduled_label_mem (S : Stage s j) {R₀ R : ℝ} (hR : R₀ ≤ R)
    (hActive : active R j) (K : Bool → Set ℝ)
    (ref : Bool → ℝ → Amp) (fit : Bool → ℝ → ℝ → Amp) (f i : Bool) {t : ℝ}
    (ht : t ∈ K i) (x : Space3) :
    label S.modes (DS.translate x (native R j (regularHeatScheduledPath ref fit f i R t))) ∈
      regularHeatScheduledLabelSet S R₀ K ref fit :=
  subset_closure ⟨R, hR, hActive, f, i, t, ht, x, rfl⟩

/-- Orthonormal mesh analysis and the native active ratio put the entire
translated set in a closed Euclidean ball. The amplitude cap is at the
original reference and fitted dates, before the native dilation. -/
theorem regularHeatScheduled_label_compact (S : Stage s j) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (K : Bool → Set ℝ) (ref : Bool → ℝ → Amp) (fit : Bool → ℝ → ℝ → Amp) {C : ℝ}
    (hNorm : ∀ R ≥ R₀, active R j → ∀ f i t, t ∈ K i →
      let y := toAmp units (regularHeatScheduledPath ref fit f i R t)
      Amplitude y ∧ normAmp y ≤ C) :
    IsCompact (regularHeatScheduledLabelSet S R₀ K ref fit) := by
  apply (isCompact_closedBall (0 : MeshSpace S.modes) (4 * C)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  rintro w ⟨R, hR, hA, f, i, t, ht, x, rfl⟩
  let y := regularHeatScheduledPath ref fit f i R t
  obtain ⟨hy, hNy⟩ := hNorm R hR hA f i t ht
  have hRatio := active_ratio R j hA
  have hr : 0 < R / r j := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hRatio.1
  have hAmp := amplitude_native (hR₀.trans_le hR) j hy
  apply mem_closedBall_zero_iff.mpr
  refine (label_norm_le S.modes (amplitude_translated hAmp x)).trans ?_
  rw [normAmp_translate_exact]
  unfold native
  rw [normAmp_smul_real (dilate_valid hr hy) hr.le, normAmp_dilate hr]
  have h₀ : 0 ≤ normAmp (toAmp units y) := by rw [← ampLp_norm hy]; exact norm_nonneg _
  exact mul_le_mul hRatio.2 hNy h₀ (by norm_num)

/-- The installed chart margin `3ρ/4` leaves an explicit coefficient collar,
so a width `ρ = c / band^7` remains usable after the first quantitative cutoff.
The outer cutoff may use any positive thickness. -/
theorem regularHeatScheduled_chart_collar (S : Stage s j)
    {Y : Set Amp} (hY : ∀ y ∈ Y, Amplitude y) {V : Set (Coeff S)} {H ρ : ℝ}
    (hρ : 0 < ρ) (hPlaced : ∀ p ∈ V, ∃ y ∈ Y, p ∈ placedCoefficients S y H (3 * ρ / 4)) :
    let a := ρ / (16 * ((S.modes.d : ℝ) + 1))
    0 < a ∧ thickening (4 * a) V ⊆ ⋃ y ∈ Y, placedCoefficients S y H ρ := by
  intro a
  have ha : 0 < a := div_pos hρ (by positivity)
  refine ⟨ha, regularHeatScheduled_thickening_placed S hY ?_ hPlaced⟩
  have hA : a * (S.modes.d : ℝ) ≤ ρ / 16 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    rw [show a * (S.modes.d : ℝ) * 16 =
      (ρ * (S.modes.d : ℝ)) / ((S.modes.d : ℝ) + 1) by
        change ρ / (16 * ((S.modes.d : ℝ) + 1)) * (S.modes.d : ℝ) * 16 = _
        field_simp]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [hρ.le])
  linarith only [hA]

end QG.Scalar.Fields
