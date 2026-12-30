import QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
import QG.Scalar.Geometry.MassVariation.MassRayMultiplierDerivative
import QG.Geometry.Constraints.Variations

/-! Cartesian Lebesgue jets give a smooth norm-valued translation orbit. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {p : ℝ≥0∞} {f : Space3 → E}

private theorem spatialDifferentialWord_clm (L : E →L[ℝ] F)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (l : List Axis) :
    spatialDifferentialWord (L ∘ f) l = L ∘ spatialDifferentialWord f l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [spatialDifferentialWord_cons, ih]
    funext x
    simp only [spatialDirection, fderiv_comp x L.differentiableAt
      ((spatialDifferentialWord_smooth hf l 1).differentiable one_ne_zero x),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Function.comp_apply]

/-- Composition by a fixed continuous linear map preserves all ordered
spatial jet norms in the same Lebesgue exponent. -/
theorem SpatialJetMemLp.clm (hf : SpatialJetMemLp p f) (L : E →L[ℝ] F) :
    SpatialJetMemLp p (L ∘ f) :=
  ⟨fun n => L.contDiff.comp (hf.smooth n), fun l => by
    rw [spatialDifferentialWord_clm L hf.smooth]
    exact L.comp_memLp' (hf.memLp l)⟩

private def fromAxis : (Axis → E) →L[ℝ] Space3 →L[ℝ] E :=
  ∑ i, ((ContinuousLinearMap.smulRightL ℝ Space3 E) (EuclideanSpace.proj i)).comp
    (ContinuousLinearMap.proj i)

private theorem fromAxis_apply (L : Space3 →L[ℝ] E) :
    fromAxis (fun i => L (axis i)) = L := by
  ext x
  simp only [fromAxis, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRightL_apply_apply]
  change (∑ i, x i • L (axis i)) = L x
  simpa only [map_sum, map_smul] using congrArg L (axis_sum x)

/-- The full Fréchet differential has the same spatial Lebesgue jet
membership as the Cartesian derivatives. -/
theorem SpatialJetMemLp.fderiv (hf : SpatialJetMemLp p f) :
    SpatialJetMemLp p (_root_.fderiv ℝ f) := by
  have h := (SpatialJetMemLp.pi fun i => hf.direction i).clm (fromAxis (E := E))
  have he : fromAxis ∘ (fun x i => spatialDirection i f x) = _root_.fderiv ℝ f :=
    funext fun x => fromAxis_apply (_root_.fderiv ℝ f x)
  exact he ▸ h

omit [NormedSpace ℝ E] in
private theorem norm_le_lpNorm_top_of_continuous (hc : Continuous f) (hf : MemLp f ∞ volume)
    (x : Space3) : ‖f x‖ ≤ lpNorm f ∞ volume := by
  have h := (volume : Measure Space3).dense_of_ae (ae_le_lpNorm_exponent_top hf)
  have hc' : IsClosed {x : Space3 | ‖f x‖ ≤ lpNorm f ∞ volume} :=
    isClosed_le hc.norm continuous_const
  apply show x ∈ {x : Space3 | ‖f x‖ ≤ lpNorm f ∞ volume} from ?_
  rw [← hc'.closure_eq, h.closure_eq]
  exact mem_univ x

/-- The top exponent spatial jet class has a uniformly continuous physical
representative at each order. -/
theorem SpatialJetMemLp.uniformContinuous (hf : SpatialJetMemLp ∞ f) : UniformContinuous f := by
  have h := hf.fderiv
  let C : ℝ≥0 := ⟨lpNorm (_root_.fderiv ℝ f) ∞ volume, lpNorm_nonneg⟩
  exact (lipschitzWith_of_nnnorm_fderiv_le (C := C) ((hf.smooth 1).differentiable one_ne_zero)
    (fun x => norm_le_lpNorm_top_of_continuous (h.smooth 0).continuous (h.memLp []) x)).uniformContinuous

variable [CompleteSpace E] [Fact (1 ≤ p)]

/-- Translation in the spatial Lebesgue multiplier norm is Cⁿ whenever
the physical field has all ordered spatial jets in the same norm. -/
theorem SpatialJetMemLp.contDiff_translate (hf : SpatialJetMemLp p f)
    (F : Lp E p (volume : Measure Space3)) (hF : ⇑F =ᵐ[volume] f) (n : ℕ) :
    ContDiff ℝ n (fun x => multiplierTranslate x F) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    by_cases h : p = (∞ : ℝ≥0∞)
    · subst p
      exact continuous_multiplierTranslate_top F hF hf.uniformContinuous
    · exact continuous_multiplierTranslate_of_ne_top h F
  | succ n ih =>
    have h := hf.fderiv
    let U := (h.memLp []).toLp (_root_.fderiv ℝ f)
    have hU : ⇑U =ᵐ[volume] _root_.fderiv ℝ f := (h.memLp []).coeFn_toLp
    exact contDiff_succ_multiplierTranslate F U hF hU
      (fun x => ((hf.smooth 1).differentiable one_ne_zero x).hasFDerivAt)
      (h.smooth 0).continuous n (ih h U hU)

end QG.Scalar.Geometry.Dirichlet
