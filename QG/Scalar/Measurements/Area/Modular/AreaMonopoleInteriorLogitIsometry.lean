import QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitRealSpan
import QG.Boson.AmpSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Extension of the installed scalar logit Gram map to the closed complex interior span. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null Set
open scoped ContDiff InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Laboratory

/-- The unchanged real smooth compact logit test profiles. -/
def AreaMonopoleLogitTest := {f : ℝ → ℝ // HasCompactSupport f ∧ ContDiff ℝ ∞ f}

private theorem test_radius (f : AreaMonopoleLogitTest) :
    ∃ R : ℝ, ∀ u, R < |u| → f.1 u = 0 := by
  obtain ⟨R, hR⟩ := f.2.1.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨R, fun u hu => ?_⟩
  by_contra hn
  have h := hR (subset_tsupport f.1 (show u ∈ Function.support f.1 from hn))
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
  exact (not_le_of_gt hu) h

open private profile_mem from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitRealSpan
open private density_measurable from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita

/-- A real logit test in the scalar Fourier covariance Hilbert space. -/
def areaMonopoleLogitTestFrequency (c : Constants) (f : AreaMonopoleLogitTest) :
    Lp ℂ 2 (areaMonopoleLogitMeasure c) :=
  (profile_mem c f.2.1 f.2.2).toLp (transform1 f.1)

theorem areaMonopoleLogitTestFrequency_ae (c : Constants) (f : AreaMonopoleLogitTest) :
    areaMonopoleLogitTestFrequency c f =ᵐ[areaMonopoleLogitMeasure c] transform1 f.1 :=
  (profile_mem c f.2.1 f.2.2).coeFn_toLp

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The test vector in the actual installed scalar interior one-particle carrier. -/
def areaMonopoleLogitTestPhysical (B : FlatInverse e H I) (t : ℝ)
    (f : AreaMonopoleLogitTest) : RealFrameAmbient :=
  ampLp (areaInteriorMonopoleOrbit B f.1 t)

private theorem test_amplitude (B : FlatInverse e H I) (t : ℝ) (f : AreaMonopoleLogitTest) :
    Amplitude (areaInteriorMonopoleOrbit B f.1 t) := by
  obtain ⟨_, hR⟩ := test_radius f
  exact (areaInteriorMonopoleOrbit_domain B f.2.2 hR t).2.1

private theorem frequency_test_inner (c : Constants) (f g : AreaMonopoleLogitTest) :
    ⟪areaMonopoleLogitTestFrequency c f, areaMonopoleLogitTestFrequency c g⟫_ℂ =
      ∫ p, (areaMonopoleLogitWeight c p : ℂ) * (conj (transform1 f.1 p) * transform1 g.1 p) := by
  rw [L2.inner_def]
  have he : (fun p => ⟪areaMonopoleLogitTestFrequency c f p, areaMonopoleLogitTestFrequency c g p⟫_ℂ)
      =ᵐ[areaMonopoleLogitMeasure c] (fun p => conj (transform1 f.1 p) * transform1 g.1 p) := by
    filter_upwards [areaMonopoleLogitTestFrequency_ae c f,
      areaMonopoleLogitTestFrequency_ae c g] with p hf hg
    rw [hf, hg, RCLike.inner_apply']
  rw [integral_congr_ae he, areaMonopoleLogitMeasure,
    integral_withDensity_eq_integral_toReal_smul (density_measurable c) (by simp)]
  simp only [ENNReal.toReal_ofReal (areaMonopoleLogitWeight_pos c _).le, Complex.real_smul]

/-- The exact installed Gram is the Gram of the frequency test family, including
the common logit translation and the physical normalization. -/
theorem areaMonopoleLogitTest_gram (B : FlatInverse e H I) (t : ℝ) (f g : AreaMonopoleLogitTest) :
    ⟪areaMonopoleLogitTestPhysical B t f, areaMonopoleLogitTestPhysical B t g⟫_ℂ =
      ⟪areaMonopoleLogitTestFrequency c f, areaMonopoleLogitTestFrequency c g⟫_ℂ := by
  obtain ⟨_, hRf⟩ := test_radius f
  obtain ⟨_, hRg⟩ := test_radius g
  rw [areaMonopoleLogitTestPhysical, areaMonopoleLogitTestPhysical,
    ampLp_inner (test_amplitude B t f) (test_amplitude B t g), frequency_test_inner]
  exact (areaMonopoleInteriorLogitGram_fourier B f.2.2 hRf g.2.2 hRg t).2

private abbrev frequencyCombination (c : Constants) :=
  Finsupp.linearCombination ℂ (areaMonopoleLogitTestFrequency c)

private abbrev physicalCombination (B : FlatInverse e H I) (t : ℝ) :=
  Finsupp.linearCombination ℂ (areaMonopoleLogitTestPhysical B t)

private theorem frequencyCombination_dense (c : Constants) : DenseRange (frequencyCombination c) := by
  apply (areaMonopoleLogitCore_realPair_dense c).mono
  rintro v ⟨f, g, hfC, hfS, hgC, hgS, hv⟩
  let F : AreaMonopoleLogitTest := ⟨f, hfC, hfS⟩
  let G : AreaMonopoleLogitTest := ⟨g, hgC, hgS⟩
  refine ⟨Finsupp.single F 1 + Finsupp.single G Complex.I, ?_⟩
  rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (areaMonopoleLogitTestFrequency c F) (Complex.I •
      areaMonopoleLogitTestFrequency c G), Lp.coeFn_smul Complex.I (areaMonopoleLogitTestFrequency c G),
    areaMonopoleLogitTestFrequency_ae c F, areaMonopoleLogitTestFrequency_ae c G, hv]
    with p hA hS hF hG hV
  simp only [hA, hS, hF, hG, hV, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl

private theorem combination_inner (B : FlatInverse e H I) (t : ℝ)
    (a b : AreaMonopoleLogitTest →₀ ℂ) :
    ⟪physicalCombination B t a, physicalCombination B t b⟫_ℂ =
      ⟪frequencyCombination c a, frequencyCombination c b⟫_ℂ := by
  simp_rw [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
    inner_smul_left, inner_smul_right, areaMonopoleLogitTest_gram]

private theorem combination_norm (B : FlatInverse e H I) (t : ℝ) (a : AreaMonopoleLogitTest →₀ ℂ) :
    ‖physicalCombination B t a‖ = ‖frequencyCombination c a‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    combination_inner B t a a]

private def ambientIsometry (B : FlatInverse e H I) (t : ℝ) :
    Lp ℂ 2 (areaMonopoleLogitMeasure c) →ₗᵢ[ℂ] RealFrameAmbient :=
  (physicalCombination B t).extendOfIsometry (frequencyCombination_dense c) (combination_norm B t)

private theorem ambientIsometry_combination (B : FlatInverse e H I) (t : ℝ) (a : AreaMonopoleLogitTest →₀ ℂ) :
    ambientIsometry B t (frequencyCombination c a) = physicalCombination B t a :=
  LinearMap.extendOfIsometry_eq _ _ _ _

/-- The closed complex span of the installed real scalar logit test vectors. -/
def areaMonopolePhysicalLogitComplexSpan (B : FlatInverse e H I) (t : ℝ) :
    Submodule ℂ RealFrameAmbient :=
  (Submodule.span ℂ (range (areaMonopoleLogitTestPhysical B t))).topologicalClosure

private theorem physicalCombination_range (B : FlatInverse e H I) (t : ℝ) :
    range (physicalCombination B t) = ↑(Submodule.span ℂ (range (areaMonopoleLogitTestPhysical B t))) :=
  congrArg (fun S : Submodule ℂ RealFrameAmbient => (S : Set RealFrameAmbient))
    (Finsupp.range_linearCombination ℂ)

private theorem ambientIsometry_range (B : FlatInverse e H I) (t : ℝ) :
    range (ambientIsometry B t) = ↑(areaMonopolePhysicalLogitComplexSpan B t) := by
  have hEq : ambientIsometry B t '' range (frequencyCombination c) =
      range (physicalCombination B t) := by
    rw [← range_comp]
    exact congrArg range (funext (ambientIsometry_combination B t))
  have h := (frequencyCombination_dense c).closure_eq
  change range (ambientIsometry B t) =
    closure (↑(Submodule.span ℂ (range (areaMonopoleLogitTestPhysical B t))) : Set RealFrameAmbient)
  rw [← physicalCombination_range, ← hEq]
  refine Subset.antisymm ?_ (closure_minimal (image_subset_range _ _) (ambientIsometry B t).isometry.isClosedEmbedding.isClosed_range)
  rw [← image_univ, ← h]
  exact image_closure_subset_closure_image (ambientIsometry B t).continuous

private def physicalIsometry (B : FlatInverse e H I) (t : ℝ) :
    Lp ℂ 2 (areaMonopoleLogitMeasure c) →ₗᵢ[ℂ] areaMonopolePhysicalLogitComplexSpan B t where
  toLinearMap := (ambientIsometry B t).toLinearMap.codRestrict _ fun v =>
    (ambientIsometry_range B t).le (mem_range_self v)
  norm_map' v := (ambientIsometry B t).norm_map v

/-- The exact covariance Hilbert space is unitarily identified with the closed
complex span of the actual installed scalar interior logit tests. -/
def areaMonopoleLogitPhysicalEquiv (B : FlatInverse e H I) (t : ℝ) :
    Lp ℂ 2 (areaMonopoleLogitMeasure c) ≃ₗᵢ[ℂ] areaMonopolePhysicalLogitComplexSpan B t :=
  LinearIsometryEquiv.ofSurjective (physicalIsometry B t) (by
    intro y
    obtain ⟨v, hv⟩ := (ambientIsometry_range B t).ge y.property
    exact ⟨v, Subtype.ext hv⟩)

/-- The unitary extends the original physical test map on every real profile. -/
theorem areaMonopoleLogitPhysicalEquiv_apply_test (B : FlatInverse e H I) (t : ℝ)
    (f : AreaMonopoleLogitTest) :
    ((areaMonopoleLogitPhysicalEquiv B t (areaMonopoleLogitTestFrequency c f) :
      areaMonopolePhysicalLogitComplexSpan B t) : RealFrameAmbient) =
      areaMonopoleLogitTestPhysical B t f := by
  have h := ambientIsometry_combination B t (Finsupp.single f 1)
  simp only [Finsupp.linearCombination_single, one_smul] at h
  exact h

end QG.Scalar.Laboratory
