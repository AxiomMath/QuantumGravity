import QG.Scalar.Scattering.Collision.Angular.SubleadingChargedGram
import QG.Scalar.Scattering.Collision.Angular.SubleadingResidual

/-! From an angular expression for the occupation-zero column to its
norm and the two-test Gram comparison, both in angular L¹. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel
open private subleadingEven_integrable from QG.Scalar.Scattering.Collision.Angular.SubleadingGeneratorElastic
open private subleadingEven_ae_eq_of_symmetric from QG.Scalar.Scattering.Collision.Angular.SubleadingInjection
open private continuous_integrable from QG.Scalar.Scattering.Collision.Angular.SubleadingRepresentation

private def targetFibre : BoundedFibreKernel Angle := by
  let F (r : ℝ) := Complex.ofReal (2*Real.pi*subleadingTensorSquare r)
  have hc : Continuous F :=
    Complex.continuous_ofReal.comp (continuous_const.mul continuous_subleadingTensorSquare)
  have h := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) (f := F) hc.continuousOn
  exact ⟨subleadingTensorTarget, hc.measurable.comp (by unfold subleadingAngle; fun_prop),
    max 0 h.choose, le_max_left _ _, fun b a =>
      (h.choose_spec _ (subleadingAngle_mem b a)).trans (le_max_right _ _)⟩

private theorem pairing_diff (K J : BoundedFibreKernel Angle) {C : ℝ}
    (h : ∀ b, ∀ᵐ a ∂phaseTwo, ‖K.value b a - J.value b a‖ ≤ C)
    {f g : Angle → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ‖subleadingPairing K.value f g - subleadingPairing J.value f g‖ ≤
      C * (∫ b, ‖g b‖ ∂phaseTwo) * (∫ a, ‖f a‖ ∂phaseTwo) := by
  let R : BoundedFibreKernel Angle :=
    ⟨fun b a => K.value b a - J.value b a, K.measurable.sub J.measurable,
      K.bound + J.bound, add_nonneg K.bound_nonneg J.bound_nonneg,
      fun b a => (norm_sub_le _ _).trans (add_le_add (K.entry_le b a) (J.entry_le b a))⟩
  have he := subleadingPairing_add R J hf hg
  rw [show (fun b a => R.value b a + J.value b a) = K.value from
    funext fun b => funext fun a => sub_add_cancel _ _] at he
  rw [he,add_sub_cancel_right]
  exact subleadingPairing_le _ h (continuous_integrable hf) (continuous_integrable hg)

namespace SmoothMixedCollision
variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

/-- The two-particle part of the exact scalar exit is tested against
the charge-corrected angular Gram kernel. -/
def SubleadingSlotGram : Prop :=
  ∀ (ξ : ℝ) (hξ : 0 < ξ) (u v : Lp ℂ 2 phaseTwo) (f g : Angle → ℂ),
    subleadingEven u =ᵐ[phaseTwo] f → subleadingEven v =ᵐ[phaseTwo] g →
    let V := D.subleadingExit hξ
    ⟪V v 0,V u 0⟫_ℂ =
      (ξ : ℂ)^2 * subleadingPairing (subleadingChargedGram c A hξ).value f g

private theorem slot_norm_price (h : D.SubleadingSlotGram)
    {B : ℝ} (hB : 0 ≤ B) {ξ : ℝ} (hξ : 0 < ξ)
    (hb : ∀ b a, ‖(subleadingChargedGram c A hξ).value b a‖ ≤ B)
    (u : Lp ℂ 2 phaseTwo) :
    ‖D.subleadingExit hξ u 0‖ ≤ ξ * Real.sqrt B * subleadingL1 u := by
  have hn : 0 ≤ subleadingL1 u := integral_nonneg fun _ => norm_nonneg _
  have hi := subleadingEven_integrable u
  have he : (∫ a, ‖subleadingEven u a‖ ∂phaseTwo) ≤ subleadingL1 u :=
    subleadingEven_integral_norm_le u
  have hpair := subleadingPairing_le (subleadingChargedGram c A hξ).value
    (fun b => .of_forall (hb b)) hi hi
  have hsq := congrArg norm (h ξ hξ u u _ _ EventuallyEq.rfl EventuallyEq.rfl)
  dsimp only at hsq
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hξ.le] at hsq
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ξ*Real.sqrt B*subleadingL1 u)).mp
  rw [hsq,mul_pow,mul_pow,Real.sq_sqrt hB]
  have hi₀ : 0 ≤ ∫ a, ‖subleadingEven u a‖ ∂phaseTwo := integral_nonneg fun _ => norm_nonneg _
  have hh := hpair.trans (mul_le_mul (mul_le_mul_of_nonneg_left he hB) he hi₀
    (mul_nonneg hB hn))
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg ξ)).trans_eq (by ring)

theorem subleadingSlotBounds_of_gram (h : D.SubleadingSlotGram) : D.SubleadingSlotBounds := by
  obtain ⟨B,hB,hb⟩ := subleadingChargedGram_bound c A
  obtain ⟨L,hL,hl,hprice⟩ := subleadingChargedGram_price c A
  refine ⟨Real.sqrt B,Real.sqrt_nonneg _,L,hl,fun ξ hξ => ⟨hL _ hξ,
    D.slot_norm_price h hB hξ (hb _ hξ),?_⟩⟩
  intro u v f g hf hg hu hv
  have he := h ξ hξ u v f g (subleadingEven_ae_eq_of_symmetric hf hu)
    (subleadingEven_ae_eq_of_symmetric hg hv)
  dsimp only at he
  rw [he, ← mul_sub, norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hξ.le]
  have hh := pairing_diff (subleadingChargedGram c A hξ) targetFibre (hprice ξ hξ) hf.1 hg.1
  have h₁ : subleadingL1 u = ∫ a, ‖f a‖ ∂phaseTwo := integral_congr_ae (hu.fun_comp norm)
  have h₂ : subleadingL1 v = ∫ b, ‖g b‖ ∂phaseTwo := integral_congr_ae (hv.fun_comp norm)
  rw [h₁,h₂]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg ξ)).trans_eq (by ring)

end SmoothMixedCollision
end QG.Scalar.Scattering
