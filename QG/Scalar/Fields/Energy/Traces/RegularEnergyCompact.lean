import QG.Scalar.Fields.Energy.Traces.RegularEnergyLocalization
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Compact extension of the prescribed regular energy quotient in a single
finite coherent coordinate space. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical.BH.FractionSymbol

private theorem regularEnergyCutoff_exists
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U K : Set V} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ θ : V → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      ∀ z ∈ K, θ =ᶠ[𝓝 z] fun _ => 1 := by
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hsmall : cthickening (ε / 4) K ⊆ thickening (ε / 2) K :=
    cthickening_subset_thickening' (by positivity) (by linarith) K
  obtain ⟨θ, hθ, _, hSupp, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_thickening isClosed_cthickening hsmall
  have hclose : tsupport θ ⊆ cthickening (ε / 2) K := by
    rw [tsupport, hSupp]
    exact closure_thickening_subset_cthickening _ _
  refine ⟨θ, hθ, hK.cthickening.of_isClosed_subset (isClosed_tsupport θ) hclose,
    hclose.trans ((cthickening_mono (by linarith) K).trans hεU), ?_⟩
  intro z hz
  have hmem := self_subset_thickening (show 0 < ε / 4 by positivity) K hz
  filter_upwards [isOpen_thickening.mem_nhds hmem] with w hw
  exact (hOne w).mp (thickening_subset_cthickening _ _ hw)

private theorem regularEnergyCutoffRatio_contDiff {n : ℕ} {χ : ℝ → ℝ} {e : ℝ}
    (he : 0 < e) (hχ : ContDiff ℝ n χ) (hzero : ∀ a ≤ e, χ a = 0) :
    ContDiff ℝ n (fun a => χ a / a ^ 2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro a
  by_cases h : a = 0
  · subst a
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds he] with w hw
    simp [hzero w hw.le]
  · exact hχ.contDiffAt.div (contDiffAt_id.pow 2) (pow_ne_zero _ h)

/-- A compact subset of the native chart admits a compact localization
agreeing locally with the actual quotient. The annular gate is preserved
globally, including at the zero probe power. -/
theorem regularEnergyCompactSymbol_exists {ι : Type*} [Fintype ι]
    (P : DS.Modes) (M : Matrix (Fin P.d) (Fin P.d) ℂ)
    (probe : ι → Amp) (χ : ℝ → ℝ) (F E : Amp → ℝ)
    {K U : Set (EuclideanSpace ℂ (Fin P.d))} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {n : ℕ} {e : ℝ} (he : 0 < e)
    (hχ : ContDiff ℝ n χ) (hzero : ∀ a ≤ e, χ a = 0)
    (hA : ContDiffOn ℝ n (regularEnergyMeshLocal P M (regularEnergyProbePower probe)) U)
    (hF : ContDiffOn ℝ n (regularEnergyMeshLocal P M F) U)
    (hE : ContDiffOn ℝ n (regularEnergyMeshLocal P M E) U)
    (hD : ContDiffOn ℝ n (regularEnergyMeshLocal P M (regularEnergyNormalization probe χ)) U)
    (hD₀ : ∀ z ∈ U, regularEnergyMeshLocal P M (regularEnergyNormalization probe χ) z ≠ 0) :
    ∃ B : EuclideanSpace ℂ (Fin P.d) → ℝ,
      ContDiff ℝ n B ∧ HasCompactSupport B ∧ tsupport B ⊆ U ∧
      (∀ z, regularEnergyMeshLocal P M (regularEnergyProbePower probe) z ≤ e → B z = 0) ∧
      ∀ z ∈ K, B =ᶠ[𝓝 z] regularEnergyMeshLocal P M (regularEnergyLocalQuotient probe χ F E) := by
  obtain ⟨θ, hθ, hθc, hθU, hθK⟩ := regularEnergyCutoff_exists hU hK hKU
  let Q := regularEnergyMeshLocal P M (regularEnergyLocalQuotient probe χ F E)
  let B := θ * Q
  have hQ : ContDiffOn ℝ n Q U := by
    exact ((regularEnergyCutoffRatio_contDiff he hχ hzero).contDiffOn.comp hA
      (mapsTo_univ _ _)).mul ((hF.sub hE).div hD hD₀)
  refine ⟨B, ?_, hθc.mul_right, tsupport_mul_subset_left.trans hθU, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact (hθ.of_le (by simp)).contDiffAt.mul (hQ.contDiffAt (hU.mem_nhds hz))
    · have hnear : (tsupport θ)ᶜ ∈ 𝓝 z :=
        (isClosed_tsupport θ).isOpen_compl.mem_nhds fun hz' => hz (hθU hz')
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hnear] with w hw
      simp [B, image_eq_zero_of_notMem_tsupport hw]
  · intro z hz
    change θ z * _ = 0
    have hg := hzero _ hz
    simp [Q, regularEnergyMeshLocal, regularEnergyLocalQuotient,
      show χ (regularEnergyProbePower probe (meshProject P M (P.vector z))) = 0 from hg]
  · intro z hz
    filter_upwards [hθK z hz] with w hw
    simp [B, Q, hw]

/-- The compact coherent symbol gives the exact prescribed spatial fit on
each input whose active translated mesh coordinates are in the agreement set.
The exterior probe power remains the uncompressed one. -/
theorem regularEnergyCompactSymbol_fitted_eq {ι : Type*} [Fintype ι]
    (P : DS.Modes) (M : Matrix (Fin P.d) (Fin P.d) ℂ)
    (probe : ι → Amp) (χ : ℝ → ℝ) (F E : Amp → ℝ)
    {e : ℝ} (hzero : ∀ a ≤ e, χ a = 0)
    (B : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hB₀ : ∀ z, regularEnergyMeshLocal P M (regularEnergyProbePower probe) z ≤ e → B z = 0)
    (z : Amp)
    (hB : ∀ y, e < regularEnergyProbePower probe (meshProject P M (DS.translate y z)) →
      B (WithLp.toLp 2 (fun i => pairAmp (P.b i) (DS.translate y z))) =
      regularEnergyLocalQuotient probe χ F E (meshProject P M (DS.translate y z))) :
    E z + (∫ y : Space3, (regularEnergyProbePower probe (DS.translate y z)) ^ 2 *
      B (WithLp.toLp 2 (fun i => pairAmp (P.b i) (DS.translate y z)))) =
      regularNativeEnergySymbol probe E (regularEnergyLocalQuotient probe χ F E)
        (meshProject P M) z := by
  unfold regularNativeEnergySymbol
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    by_cases hy : e < regularEnergyProbePower probe (meshProject P M (DS.translate y z))
    · rw [hB y hy]
    · have hgate := le_of_not_gt hy
      have hb := hB₀ (WithLp.toLp 2 (fun i => pairAmp (P.b i) (DS.translate y z))) (by
        rwa [regularEnergyMeshLocal_at_label])
      simp [hb, regularEnergyLocalQuotient, hzero _ hgate]

/-- A physical symmetry preserving the probe power and intertwining
translations by a spatial isometry also preserves the exact Lebesgue
normalizer. This applies before selecting a compact extension. -/
theorem regularEnergyNormalization_symmetry {ι : Type*} [Fintype ι]
    (probe : ι → Amp) (χ : ℝ → ℝ) (T : Amp → Amp) (V : Space3 ≃ₗᵢ[ℝ] Space3)
    (hT : ∀ y z, DS.translate y (T z) = T (DS.translate (V y) z))
    (hA : ∀ z, regularEnergyProbePower probe (T z) = regularEnergyProbePower probe z)
    (z : Amp) :
    regularEnergyNormalization probe χ (T z) = regularEnergyNormalization probe χ z := by
  simp only [regularEnergyNormalization, hT, hA]
  exact V.measurePreserving.integral_comp V.toHomeomorph.measurableEmbedding
    (fun y => χ (regularEnergyProbePower probe (DS.translate y z)))

theorem regularEnergyLocalQuotient_symmetry {ι : Type*} [Fintype ι]
    (probe : ι → Amp) (χ : ℝ → ℝ) (F E : Amp → ℝ)
    (T : Amp → Amp) (V : Space3 ≃ₗᵢ[ℝ] Space3)
    (hT : ∀ y z, DS.translate y (T z) = T (DS.translate (V y) z))
    (hA : ∀ z, regularEnergyProbePower probe (T z) = regularEnergyProbePower probe z)
    (z : Amp) (hF : F (T z) = F z) (hE : E (T z) = E z) :
    regularEnergyLocalQuotient probe χ F E (T z) = regularEnergyLocalQuotient probe χ F E z := by
  simp only [regularEnergyLocalQuotient, hA, hF, hE,
    regularEnergyNormalization_symmetry probe χ T V hT hA z]

/-- The agreement on each symmetry-transformed input passes to the
prescribed common average with its original measure. -/
theorem regularEnergyCompactSymbol_average_fitted_eq {ι G : Type*} [Fintype ι]
    [MeasurableSpace G] (μ : Measure G) (T : G → Amp)
    (P : DS.Modes) (M : Matrix (Fin P.d) (Fin P.d) ℂ)
    (probe : ι → Amp) (χ : ℝ → ℝ) (F E : Amp → ℝ)
    {e : ℝ} (hzero : ∀ a ≤ e, χ a = 0)
    (B : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (hB₀ : ∀ z, regularEnergyMeshLocal P M (regularEnergyProbePower probe) z ≤ e → B z = 0)
    (hB : ∀ g y, e < regularEnergyProbePower probe (meshProject P M (DS.translate y (T g))) →
      B (WithLp.toLp 2 (fun i => pairAmp (P.b i) (DS.translate y (T g)))) =
        regularEnergyLocalQuotient probe χ F E (meshProject P M (DS.translate y (T g)))) :
    (∫ g, E (T g) + (∫ y : Space3, (regularEnergyProbePower probe (DS.translate y (T g))) ^ 2 *
      B (WithLp.toLp 2 (fun i => pairAmp (P.b i) (DS.translate y (T g))))) ∂μ) =
    ∫ g, regularNativeEnergySymbol probe E (regularEnergyLocalQuotient probe χ F E)
      (meshProject P M) (T g) ∂μ := by
  exact integral_congr_ae (ae_of_all _ fun g =>
    regularEnergyCompactSymbol_fitted_eq P M probe χ F E hzero B hB₀ (T g) (hB g))

end QG.Scalar.Fields
