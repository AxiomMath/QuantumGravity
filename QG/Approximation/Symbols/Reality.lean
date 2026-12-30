import QG.Approximation.Symbols.Fourier
import QG.Approximation.Symbols.SchwartzAction

/-! The odd spatial changes preserve Fourier reality. The angular
constant cancels on pulling the change back to real test functions. -/

noncomputable section
open SchwartzMap FourierTransform MeasureTheory
open scoped ComplexConjugate FourierTransform
namespace QG.Approximation
open ScalarModel

def spectrumMap : SpectrumTest →L[ℝ] SpectrumTest :=
  (compCLMOfContinuousLinearEquiv ℝ angularScale).comp (fourierCLM ℝ SpectrumTest)

def inverseSpectrum : SpectrumTest →L[ℝ] SpectrumTest :=
  (fourierInvCLM ℝ SpectrumTest).comp (compCLMOfContinuousLinearEquiv ℝ angularScale.symm)

theorem spectrumMap_apply (u : SpectrumTest) (k : Space3) :
    spectrumMap u k = 𝓕 u (angularScale k) := rfl

theorem spectrumMap_left (u : SpectrumTest) : inverseSpectrum (spectrumMap u) = u := by
  have he : compCLMOfContinuousLinearEquiv ℝ angularScale.symm (spectrumMap u) = 𝓕 u := by
    ext k
    change 𝓕 u (angularScale (angularScale.symm k)) = _
    rw [angularScale.apply_symm_apply]
  change 𝓕⁻ (compCLMOfContinuousLinearEquiv ℝ angularScale.symm (spectrumMap u)) = _
  rw [he, fourierInv_fourier_eq]

theorem spectrumMap_right (u : SpectrumTest) : spectrumMap (inverseSpectrum u) = u := by
  ext k
  rw [spectrumMap_apply]
  change 𝓕 (𝓕⁻ (compCLMOfContinuousLinearEquiv ℝ angularScale.symm u)) (angularScale k) = _
  rw [fourier_fourierInv_eq]
  change u (angularScale.symm (angularScale k)) = _
  rw [angularScale.symm_apply_apply]

def conjugate : SpectrumTest →L[ℝ] SpectrumTest :=
  postcompCLM Complex.conjCLE.toContinuousLinearMap

theorem conjugate_apply (u : SpectrumTest) (x : Space3) : conjugate u x = conj (u x) := rfl

theorem spectrumMap_conjugate (u : SpectrumTest) (k : Space3) :
    spectrumMap (conjugate u) k = conj (spectrumMap u (-k)) := by
  rw [spectrumMap_apply, spectrumMap_apply, map_neg, SchwartzMap.fourier_coe,
    SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [conjugate_apply, smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_right,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

def Reality (u : SpectrumTest) : Prop := ∀ k, conj (u (-k)) = u k

def analyze : Test →L[ℝ] SpectrumTest := spectrumMap.comp (postcompCLM Complex.ofRealCLM)

def synthesize : SpectrumTest →L[ℝ] Test := (postcompCLM Complex.reCLM).comp inverseSpectrum

theorem analyze_reality (u : Test) : Reality (analyze u) := by
  have hc : conjugate (complexify u) = complexify u := by
    ext x
    exact Complex.conj_ofReal _
  intro k
  change conj (spectrumMap (complexify u) (-k)) = _
  rw [← spectrumMap_conjugate, hc]
  rfl

theorem analyze_synthesize {u : SpectrumTest} (hu : Reality u) : analyze (synthesize u) = u := by
  have he : conjugate (inverseSpectrum u) = inverseSpectrum u := by
    apply Function.LeftInverse.injective spectrumMap_left
    ext k
    rw [spectrumMap_conjugate, spectrumMap_right]
    exact hu k
  have hc : complexify (synthesize u) = inverseSpectrum u := by
    ext x
    exact Complex.conj_eq_iff_re.mp
      (congrArg (fun f : SpectrumTest => f x) he)
  change spectrumMap (complexify (synthesize u)) = _
  rw [hc, spectrumMap_right]

@[simp] theorem synthesize_analyze (u : Test) : synthesize (analyze u) = u := by
  change postcompCLM Complex.reCLM (inverseSpectrum (spectrumMap (complexify u))) = u
  rw [spectrumMap_left]
  ext x
  rfl

theorem analyze_injective : Function.Injective analyze :=
  Function.LeftInverse.injective synthesize_analyze

theorem transform_analyze (u : Test) (k : Space3) :
    transform u k = ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) * analyze u k :=
  transform_eq u k

namespace SpatialChange
variable {f g : SpatialFamily} (h : SpatialChange f g) (i : SpatialChange g f)

theorem pull_reality (t : Code) {u : SpectrumTest} (hu : Reality u) :
    Reality (h.pull i t u) := by
  intro k
  rw [pull_apply, pull_apply, h.even, h.odd, Complex.real_smul, Complex.real_smul, map_mul,
    Complex.conj_ofReal, hu]

def onTest (t : Code) : Test →L[ℝ] Test :=
  synthesize.comp ((h.pull i t).comp analyze)

theorem analyze_onTest (t : Code) (u : Test) :
    analyze (h.onTest i t u) = h.pull i t (analyze u) :=
  analyze_synthesize (h.pull_reality i _ (analyze_reality u))

theorem transform_onTest (t : Code) (u : Test) (k : Space3) :
    transform (h.onTest i t u) k = multiplier f t k * transform u (f t k) := by
  rw [transform_analyze, analyze_onTest, pull_apply, Complex.real_smul, transform_analyze]
  ring

theorem onTest_inverse (t : Code) (u : Test) :
    h.onTest i t (i.onTest h t u) = u := by
  apply analyze_injective
  rw [analyze_onTest, analyze_onTest, pull_inverse]

def testEquiv (t : Code) : Test ≃L[ℝ] Test where
  toFun := h.onTest i t
  invFun := i.onTest h t
  left_inv := i.onTest_inverse h t
  right_inv := h.onTest_inverse i t
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (h.onTest i t).continuous
  continuous_invFun := (i.onTest h t).continuous

theorem continuous_test {T : Type} [TopologicalSpace T] [CompactSpace T]
    {e : T → Code} (he : Continuous e) :
    Continuous (fun z : T × Test => h.testEquiv i (e z.1) z.2) :=
  synthesize.continuous.comp ((h.continuous_pull i he).comp
    (continuous_fst.prodMk (analyze.continuous.comp continuous_snd)))

end SpatialChange
end QG.Approximation
