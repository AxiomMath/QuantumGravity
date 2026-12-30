import QG.Recognition.Spectral
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Borel resolution of the bounded overlap operator in the upper cell map.
The realization is obtained from the continuous calculus and its positive
vector measures. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate CompactlySupported

namespace QG.Scalar.Scattering
open ScalarModel Recognition

variable {H : Hilbert} {X : Type} [MetricSpace X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private def continuousFitTests : TestsL2 X C(X, ℂ) where
  val f := f
  bb f := ⟨f.continuous.measurable, ‖f‖, fun x => ContinuousMap.norm_coe_le_norm f x⟩
  total μ := by
    intro hμ
    rw [totalSpan]
    have h := ContinuousMap.toLp_denseRange (𝕜 := ℂ) (E := ℂ) (p := 2) (μ := μ)
      (by norm_num : (2 : ENNReal) ≠ ⊤)
    refine h.mono ?_
    rintro _ ⟨f, rfl⟩
    apply Submodule.subset_span
    refine ⟨f, ?_⟩
    apply Lp.ext
    exact (sqCoe (bbLp μ ⟨f.continuous.measurable, ‖f‖,
      fun x => ContinuousMap.norm_coe_le_norm f x⟩)).trans
      (ContinuousMap.coeFn_toLp μ f).symm
  unit := 1
  one := rfl
  prod := (· * ·)
  mul _ _ := rfl
  adj := star
  star_eq _ := rfl

private def continuousFitAction (φ : C(X, ℂ) →⋆ₐ[ℂ] Op H) :
    Action (continuousFitTests (X := X)) H where
  U := φ
  unit := map_one φ
  mul := map_mul φ
  adj := map_star φ

private def fitComplex (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem fitComplex_nonneg (φ : C(X, ℂ) →⋆ₐ[ℂ] Op H)
    (f : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) (v : H.E) :
    0 ≤ (⟪v, φ (fitComplex f) v⟫_ℂ).re := by
  let g : C(X, ℂ) :=
    ⟨fun x => (Real.sqrt (f x) : ℂ), Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp f.continuous)⟩
  have h : fitComplex f = star g * g := by
    ext x
    dsimp [fitComplex, g]
    change (f x : ℂ) = conj (Real.sqrt (f x) : ℂ) * (Real.sqrt (f x) : ℂ)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hf x)]
  rw [h, map_mul, map_star]
  change 0 ≤ (⟪v, (φ g).adjoint (φ g v)⟫_ℂ).re
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    using sq_nonneg ‖φ g v‖

private def fitPositiveForm (φ : C(X, ℂ) →⋆ₐ[ℂ] Op H) (v : H.E) : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (⟪v, φ (fitComplex f.toContinuousMap) v⟫_ℂ).re
  map_add' f g := by
    have hf : fitComplex (f + g).toContinuousMap =
        fitComplex f.toContinuousMap + fitComplex g.toContinuousMap := by ext x; simp [fitComplex]
    rw [hf, map_add, add_apply, inner_add_right, Complex.add_re]
  map_smul' a f := by
    have hf : fitComplex (a • f).toContinuousMap =
        (a : ℂ) • fitComplex f.toContinuousMap := by ext x; simp [fitComplex]
    rw [hf, map_smul, smul_apply, inner_smul_right, Complex.mul_re]
    simp
  monotone' f g h := by
    have hf : fitComplex (g - f).toContinuousMap =
        fitComplex g.toContinuousMap - fitComplex f.toContinuousMap := by ext x; simp [fitComplex]
    have hp := fitComplex_nonneg φ (g-f).toContinuousMap
      (fun x => sub_nonneg.mpr (h x)) v
    rwa [hf, map_sub, sub_apply, inner_sub_right,
      Complex.sub_re, sub_nonneg] at hp

private theorem fitMeasure_represents (φ : C(X, ℂ) →⋆ₐ[ℂ] Op H) (v : H.E) :
    Represents (continuousFitAction φ) v (RealRMK.rieszMeasure (fitPositiveForm φ v)) := by
  let Λ := fitPositiveForm φ v
  let μ := RealRMK.rieszMeasure Λ
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure Λ))
  refine ⟨inferInstanceAs (IsFiniteMeasure μ), fun f => ?_⟩
  let fR : C(X, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fI : C(X, ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
  let fRc : C_c(X, ℝ) := ⟨fR, HasCompactSupport.of_compactSpace _⟩
  let fIc : C_c(X, ℝ) := ⟨fI, HasCompactSupport.of_compactSpace _⟩
  have hreal (g : C_c(X, ℝ)) :
      (⟪v, φ (fitComplex g.toContinuousMap) v⟫_ℂ).re = ∫ x, g x ∂μ :=
    (RealRMK.integral_rieszMeasure Λ g).symm
  have himag (g : C(X, ℝ)) : (⟪v, φ (fitComplex g) v⟫_ℂ).im = 0 := by
    have hs : star (fitComplex g) = fitComplex g := by
      ext x
      simp [fitComplex]
    have he := congrArg (fun z : ℂ => z.im) (show conj ⟪v, φ (fitComplex g) v⟫_ℂ =
        ⟪v, φ (fitComplex g) v⟫_ℂ by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right]
      change ⟪v, star (φ (fitComplex g)) v⟫_ℂ = _
      rw [← map_star, hs])
    simp only [Complex.conj_im] at he
    linarith
  have hpart (g : C_c(X, ℝ)) :
      ⟪v, φ (fitComplex g.toContinuousMap) v⟫_ℂ = ∫ x, (g x : ℂ) ∂μ := by
    rw [integral_complex_ofReal]
    apply Complex.ext
    · rw [Complex.ofReal_re, hreal]
    · rw [Complex.ofReal_im, himag]
  have hf : f = fitComplex fRc.toContinuousMap + Complex.I • fitComplex fIc.toContinuousMap := by
    ext x
    change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  change ⟪v, φ f v⟫_ℂ = ∫ x, f x ∂μ
  rw [hf, map_add, map_smul, add_apply, smul_apply,
    inner_add_right, inner_smul_right, hpart fRc, hpart fIc]
  change (∫ x, (fRc x : ℂ) ∂μ) + Complex.I * (∫ x, (fIc x : ℂ) ∂μ) =
    ∫ x, (fRc x : ℂ) + Complex.I * (fIc x : ℂ) ∂μ
  rw [integral_add, integral_const_mul]
  · exact (Complex.continuous_ofReal.comp fR.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp fI.continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Extend a continuous functional calculus on a compact spectrum to the
test-law spectral resolution used by the canonical construction. -/
theorem exists_spectral_of_continuousFit (φ : C(X, ℂ) →⋆ₐ[ℂ] Op H) :
    ∃ S : Spectral H X, ∀ f : C(X, ℂ), S.bounded f = φ f := by
  have htotal : Total (fun v : H.E => v) := by
    rw [totalSpan]
    refine dense_univ.mono fun v _ => Submodule.subset_span ?_
    exact ⟨v, rfl⟩
  obtain ⟨S, _, hS⟩ := spectralOfLaws htotal (fitMeasure_represents φ)
  exact ⟨S, hS⟩

/-- The upper overlap operator has a Borel resolution on its actual compact
spectrum, and its first bounded spectral coordinate is the operator itself. -/
theorem exists_fitOverlap_spectral (T : Op H) (hT : IsSelfAdjoint T) :
    ∃ S : Spectral H (spectrum ℂ T), S.bounded Subtype.val = T := by
  let : CompactSpace (spectrum ℂ T) :=
    isCompact_iff_compactSpace.mp (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) T)
  obtain ⟨S, hS⟩ := exists_spectral_of_continuousFit (cfcHom (R := ℂ) hT.isStarNormal)
  exact ⟨S, (hS ⟨Subtype.val, continuous_subtype_val⟩).trans (cfcHom_id hT.isStarNormal)⟩

end QG.Scalar.Scattering
