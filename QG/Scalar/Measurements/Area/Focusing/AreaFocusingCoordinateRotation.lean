import QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialGeometryRotation

/-! Proper rotations reduce tangential tensor identities to one unit normal. -/

noncomputable section

open Matrix QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Scalar.Barriers
open QG.Scalar.Binding QG.Scalar.Records

namespace QG.Scalar.Laboratory

open private vacancyFrameBasis vacancyAxes vacancyFrameResidual
  vacancyAxes_proper vacancyFrameResidual_ne_zero_iff
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private axisRotation_mulVec axisRotation_rankOne axisRotation_mat_mul axisRotation_trace
  from QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialFourierRotation
open private axial_partial_rotation crossMatrix_mulVec_rotate
  from QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialGeometryRotation

open scoped InnerProductSpace

private theorem exists_coordinateRotation (n : Space3) (hn : ‖n‖ = 1) :
    ∃ R : VacancyRotation, R.val (axis 0) = n := by
  have hn0 : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hs : (ℝ ∙ n : Submodule ℝ Space3) ≠ ⊤ := by
    intro he
    have hdim := finrank_span_singleton (K := ℝ) hn0
    rw [he, finrank_top] at hdim
    norm_num [Space3, Axis] at hdim
  obtain ⟨b, hb⟩ := SetLike.exists_notMem_of_ne_top (ℝ ∙ n : Submodule ℝ Space3) hs
  have hres : vacancyFrameResidual n b ≠ 0 := by
    rw [vacancyFrameResidual_ne_zero_iff hn0, LinearIndependent.pair_iff' hn0]
    intro r hr
    exact hb (hr ▸ Submodule.smul_mem _ r (Submodule.mem_span_singleton_self n))
  let a : VacancyProperFrame := ⟨vacancyAxes n b, vacancyAxes_proper hn0 hres⟩
  refine ⟨a.rotation, ?_⟩
  rw [a.rotation_axis]
  change NormedSpace.normalize n = n
  simp [NormedSpace.normalize,hn]

/-- Cartesian directional derivative with a constant direction. -/
def focusingDirectionalDerivative (v : Space3) (f : Function3) : Function3 :=
  fun x => ∑ a : Axis, v a * partialD f a x

/-- Directional derivative along the generator of proper rotations about a fixed axis. -/
def focusingAngularDerivative (v : Space3) (f : Function3) : Function3 :=
  fun x => ∑ a : Axis, (crossMatrix v *ᵥ (fun i => x i)) a * partialD f a x

private theorem focusingDirectionalDerivative_inner (v : Space3) (f : Function3) (x : Space3) :
    focusingDirectionalDerivative v f x = ⟪v, WithLp.toLp 2 (fun i => partialD f i x)⟫_ℝ := by
  change (∑ a : Axis, v a * partialD f a x) = _
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem focusingGradient_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3)
    {f : Function3} (hf : Differentiable ℝ f) (x : Space3) :
    WithLp.toLp 2 (fun i => partialD (f ∘ U.symm) i (U x)) =
      U (WithLp.toLp 2 (fun i => partialD f i x)) := by
  apply WithLp.ofLp_injective
  change (fun i => partialD (f ∘ U.symm) i (U x)) =
    (fun i => U (WithLp.toLp 2 (fun j => partialD f j x)) i)
  rw [← axisRotation_mulVec]
  funext a
  simp [axial_partial_rotation U hf,Matrix.mulVec,dotProduct]

theorem focusingDirectionalDerivative_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3)
    (v : Space3) {f : Function3} (hf : Differentiable ℝ f) :
    focusingDirectionalDerivative (U v) (f ∘ U.symm) =
      focusingDirectionalDerivative v f ∘ U.symm := by
  funext y
  obtain ⟨x,rfl⟩ := U.surjective y
  rw [Function.comp_apply,U.symm_apply_apply,focusingDirectionalDerivative_inner,
    focusingDirectionalDerivative_inner,focusingGradient_rotation U hf,U.inner_map_map]

private theorem focusingAngularDerivative_asDirectional (v : Space3) (f : Function3) (x : Space3) :
    focusingAngularDerivative v f x =
      focusingDirectionalDerivative (WithLp.toLp 2 (crossMatrix v *ᵥ (fun i => x i))) f x := rfl

theorem focusingAngularDerivative_rotation (R : VacancyRotation) (v : Space3)
    {f : Function3} (hf : Differentiable ℝ f) :
    focusingAngularDerivative (R.val v) (f ∘ R.val.symm) =
      focusingAngularDerivative v f ∘ R.val.symm := by
  funext y
  obtain ⟨x,rfl⟩ := R.val.surjective y
  simp only [Function.comp_apply,R.val.symm_apply_apply,focusingAngularDerivative_asDirectional]
  rw [crossMatrix_mulVec_rotate,focusingDirectionalDerivative_rotation _ _ hf,
    Function.comp_apply,R.val.symm_apply_apply]

end QG.Scalar.Laboratory
