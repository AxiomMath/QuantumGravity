import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledGeometry
import QG.Scalar.Geometry.CalibrationNative.NativeLaunchPlacedGerms
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshSmoothCoordinates

/-! The installed compact-date charts on the quantitative coefficient collar. -/

noncomputable section

open Function Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeRadialRatio
  NativeCoefficientPlacedCover NativeMeshSmooth

variable {s : Schedule} {j : ℕ}

/-- The projected mesh map preserves upper bounds for derivatives on
the preimage of an open coefficient set. This includes the weighted
coordinates of the native radial datum. -/
theorem regularHeatScheduled_pullback_profile (S : Stage s j)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {U : Set (Coeff S)} (hU : IsOpen U) {f : Coeff S → E} (hf : ContDiffOn ℝ k f U)
    {D : ℕ → ℝ} (hD : ∀ n ≤ k, ∀ q ∈ U, ‖iteratedFDeriv ℝ n f q‖ ≤ D n) :
    let T := regularHeatMeshProjection S
    ContDiffOn ℝ k (f ∘ T) (T ⁻¹' U) ∧
      ∀ n ≤ k, ∀ w ∈ T ⁻¹' U, ‖iteratedFDeriv ℝ n (f ∘ T) w‖ ≤ D n := by
  intro T
  refine ⟨hf.comp_continuousLinearMap T, ?_⟩
  intro n hn w hw
  have hOpen : IsOpen (T ⁻¹' U) := hU.preimage T.continuous
  have hDeriv := T.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hOpen.uniqueDiffOn hw
    (i := n) (by exact_mod_cast hn)
  have hLeft (f : MeshSpace S.modes → E) :
      iteratedFDerivWithin ℝ n f (T ⁻¹' U) w = iteratedFDeriv ℝ n f w :=
    iteratedFDerivWithin_of_isOpen n hOpen hw
  have hRight (f : Coeff S → E) :
      iteratedFDerivWithin ℝ n f U (T w) = iteratedFDeriv ℝ n f (T w) :=
    iteratedFDerivWithin_of_isOpen n hU hw
  simp only [hLeft, hRight] at hDeriv
  rw [hDeriv]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f (T w)‖ * ‖T‖ ^ n := by
      simpa using (iteratedFDeriv ℝ n f (T w)).norm_compContinuousLinearMap_le (fun _ => T)
    _ ≤ ‖iteratedFDeriv ℝ n f (T w)‖ * 1 :=
      mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg T) (regularHeatMeshProjection_norm_le_one S) n).trans_eq
          (one_pow n)) (norm_nonneg _)
    _ ≤ D n := by simpa only [mul_one] using hD n hn (T w) hw

/-- The literal inverse-dilated radial coordinates are smooth on a
coefficient collar once the original aperture stays positive there. -/
theorem regularHeatScheduled_projected_coordinates (S : Stage s j)
    {U : Set (Coeff S)} {L : ℝ} (hL : 0 < L) (m k : ℕ)
    (hA : ∀ p ∈ U, 0 < aperture S p) :
    ContDiffOn ℝ k (fun p => coordinates m (dilatedEnergy L⁻¹ (toEnergy units (datum S p)))) U ∧
    ContDiffOn ℝ k
      (fun w => coordinates m (dilatedEnergy L⁻¹
        (toEnergy units (datum S (NativeMeshInputSymbol.projectCoefficients S w)))))
      ((NativeMeshInputSymbol.projectCoefficients S) ⁻¹' U) := by
  have hf : ContDiffOn ℝ k
      (fun p => coordinates m (dilatedEnergy L⁻¹ (toEnergy units (datum S p)))) U :=
    fun p hp => (mesh_coordinates_contDiffAt S p (hA p hp) (inv_pos.mpr hL) m k).contDiffWithinAt
  exact ⟨hf, hf.comp_continuousLinearMap (regularHeatMeshProjection S)⟩

set_option maxHeartbeats 900000 in
/-- A compact set of continuation dates supplies one selected chart width.
Coverage of the closed coefficient collar supplies a stagewise finite
derivative profile on that same collar. The chart's installed tube
condition concerns the open charts used to differentiate the ratio. -/
theorem regularHeatScheduled_ratio_on_selected_collar
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (hKn : K.Nonempty) (k : ℕ) :
    ∃ ε > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j), S.valid →
      ∀ {V : Set (Coeff S)}, IsCompact V → ∀ {a : ℝ},
      (∀ p ∈ cthickening (4 * a) V, ∃ t ∈ K, ∃ (L : ℝ) (I : Set (Coeff S)),
        0 < L ∧ IsOpen I ∧ p ∈ I ∧
        ∀ q ∈ I, amplitude S q ∈ S.tube ∧
          xNorm 6 (dilatedEnergy L⁻¹ (toEnergy units (datum S q)) - A.y t) < ε) →
      ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
        ContDiffOn ℝ (k + 1 : ℕ) (ratio S) (thickening (4 * a) V) ∧
        ∀ n ≤ k + 1, ∀ p ∈ cthickening (4 * a) V, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n := by
  classical
  obtain ⟨ε, hε, hRatio⟩ := continuation_compact_ratio_overlap A hK hKn k
  refine ⟨ε, hε, ?_⟩
  intro s j S hValid V hV a hCover
  let U := cthickening (4 * a) V
  have hU : IsCompact U := hV.cthickening
  have hSmooth (p : Coeff S) (hp : p ∈ U) : ContDiffAt ℝ (k + 1 : ℕ) (ratio S) p := by
    obtain ⟨t, ht, L, I, hL, hI, hpI, h⟩ := hCover p hp
    simpa only [Nat.cast_succ] using hRatio ⟨t, ht⟩ S hValid hL hI h p hpI
  have hPrice (n : ℕ) : ∃ D ≥ (0 : ℝ), n ≤ k + 1 →
      ∀ p ∈ U, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D := by
    by_cases hn : n ≤ k + 1
    · have hCont : ContinuousOn (fun p => ‖iteratedFDeriv ℝ n (ratio S) p‖) U := fun p hp =>
        ((hSmooth p hp).continuousAt_iteratedFDeriv (by exact_mod_cast hn)).continuousWithinAt.norm
      obtain ⟨D, hD⟩ := (hU.image_of_continuousOn hCont).bddAbove
      exact ⟨max D 0, le_max_right _ _, fun _ p hp => (hD ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h => (hn h).elim⟩
  choose D hD₀ hD using hPrice
  exact ⟨D, hD₀, (fun p hp => (hSmooth p (thickening_subset_cthickening _ _ hp)).contDiffWithinAt), hD⟩

end QG.Scalar.Fields
