import QG.Approximation.Symbols.Conic

/-! The derivative of a degree-one change is invariant along exterior
rays. Its determinant stays nonzero by the explicit smooth inverse. -/

noncomputable section
open Set Filter NormedSpace
open scoped ContDiff Topology
namespace QG.Approximation
open ScalarModel

theorem smooth_det : ContDiff ℝ ∞ (fun A : Space3 →L[ℝ] Space3 => A.det) := by
  let b := Module.finBasis ℝ Space3
  change ContDiff ℝ ∞ (fun A : Space3 →L[ℝ] Space3 => LinearMap.det A.toLinearMap)
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply ContDiff.sum
  intro σ _
  have h (i j) : ContDiff ℝ ∞ (fun A : Space3 →L[ℝ] Space3 =>
      b.repr (A.toLinearMap (b i)) j) :=
    ((b.coord j).toContinuousLinearMap).contDiff.comp
      (ContinuousLinearMap.apply ℝ Space3 (b i)).contDiff
  have hs (s : Finset _) : ContDiff ℝ ∞ (fun A : Space3 →L[ℝ] Space3 =>
      ∏ i ∈ s, b.repr (A.toLinearMap (b i)) (σ i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiff_const
    | insert i s hi ih => simp_rw [Finset.prod_insert hi]; exact (h i _).mul ih
  exact contDiff_const.mul (hs _)

theorem scaled_deriv {f : Space3 → Space3} (hf : ContDiff ℝ ∞ f) (x : Space3)
    {a : ℝ} (ha : a ≠ 0) (h : (fun z => f (a • z)) =ᶠ[𝓝 x] a • f) :
    fderiv ℝ f (a • x) = fderiv ℝ f x := by
  have h1 := (h.iteratedFDeriv ℝ 1).eq_of_nhds
  have hs : ContDiff ℝ (↑(1:ℕ)) f := hf.of_le (by simp)
  rw [iteratedFDeriv_comp_const_smul a hs, iteratedFDeriv_const_smul_apply hs.contDiffAt,
    pow_one] at h1
  have he := smul_right_injective _ ha h1
  ext v : 1
  exact (iteratedFDeriv_one_apply (x := a • x) (f := f) (𝕜 := ℝ) (fun _ => v)).symm.trans
    ((congrArg (fun L : Space3 [×1]→L[ℝ] Space3 => L (fun _ => v)) he).trans
      (iteratedFDeriv_one_apply _))

abbrev SpatialFamily := Code → Space3 → Space3

def multiplier (f : SpatialFamily) (t : Code) (x : Space3) :=
  Real.sqrt |(fderiv ℝ (f t) x).det|

structure SpatialChange (f g : SpatialFamily) : Prop where
  smooth : SmoothFamily f
  exterior : HomogeneousAtInfinity 1 f
  odd : ∀ t x, f t (-x) = -f t x
  ray : ∀ t x, ∃ a : ℝ, 0 < a ∧ f t x = a • x
  inverse : ∀ t x, g t (f t x) = x

theorem Direction.forward_spec (D : Direction) : SpatialChange D.forward D.backward :=
  ⟨D.smooth_forward, D.forward_homogeneous, D.forward_neg, D.forward_ray, D.backward_forward⟩

theorem Direction.backward_spec (D : Direction) : SpatialChange D.backward D.forward :=
  ⟨D.smooth_backward, D.backward_homogeneous, D.backward_neg, D.backward_ray, D.forward_backward⟩

namespace SpatialChange
variable {f g : SpatialFamily} (h : SpatialChange f g) (i : SpatialChange g f)

include h in
theorem even (t : Code) (x : Space3) : multiplier f t (-x) = multiplier f t x := by
  have h' := scaled_deriv (h.smooth.slice t) x (a := -1) (by norm_num)
    (.of_forall fun z => by simp [h.odd])
  rw [neg_one_smul] at h'
  rw [multiplier, multiplier, h']

include h in
theorem multiplier_exterior : HomogeneousAtInfinity 0 (multiplier f) := by
  intro K hK
  obtain ⟨R,hR,hf⟩ := h.exterior _ hK
  refine ⟨R,hR,fun t ht x hx a ha => ?_⟩
  have he : (fun z => f t (a • z)) =ᶠ[𝓝 x] a • f t := by
    filter_upwards [continuousAt_id.norm.eventually (eventually_gt_nhds hx)] with z hz
    simpa only [pow_one, Pi.smul_apply] using hf t ht z hz a ha
  rw [multiplier, multiplier, scaled_deriv (h.smooth.slice t) x (zero_lt_one.trans_le ha).ne' he,
    pow_zero, one_smul]

include h i

theorem det_mul (t : Code) (x : Space3) :
    (fderiv ℝ (g t) (f t x)).det * (fderiv ℝ (f t) x).det = 1 := by
  have hc := fderiv_comp x ((i.smooth.slice t).differentiable (by simp) (f t x))
    ((h.smooth.slice t).differentiable (by simp) x)
  rw [show g t ∘ f t = id from funext (h.inverse t), fderiv_id] at hc
  change (fderiv ℝ (g t) (f t x)).toLinearMap.det * (fderiv ℝ (f t) x).toLinearMap.det = _
  rw [← LinearMap.det_comp]
  exact (congrArg ContinuousLinearMap.det hc.symm).trans LinearMap.det_id

theorem multiplier_inverse (t : Code) (x : Space3) :
    multiplier g t (f t x) * multiplier f t x = 1 := by
  unfold multiplier
  rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul, h.det_mul i, abs_one, Real.sqrt_one]

theorem multiplier_smooth : SmoothFamily (multiplier f) := by
  have hd : ContDiff ℝ ∞ (fun p : Code × Space3 => (fderiv ℝ (f p.1) p.2).det) :=
    smooth_det.comp h.smooth.diff
  have he (p : Code × Space3) : (fderiv ℝ (f p.1) p.2).det ≠ 0 :=
    right_ne_zero_of_mul (by rw [h.det_mul i p.1 p.2]; exact one_ne_zero)
  exact (hd.abs he).sqrt fun p => abs_ne_zero.mpr (he p)

end SpatialChange
end QG.Approximation
