import QG.Scalar.Scattering.Collision.Angular.SubleadingRepresentation
import QG.Scalar.Scattering.Collision.Angular.SubleadingZonal
import QG.Scalar.Scattering.Collision.Angular.SubleadingRotation
import QG.Scalar.Scattering.Collision.Angular.SubleadingInjection
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! The residual sesquilinear form on continuous packet tests. All
representatives are fixed at a common invariant mass before narrowing. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate InnerProductSpace Topology
namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding
open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment

private local instance : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩
local notation "Test" => C(Angle, ℂ)
local notation "Form" => Test →L⋆[ℂ] Test →L[ℂ] ℂ

def subleadingTensorFibre (ξ : ℝ) : BoundedFibreKernel Angle := by
  let f (z : Angle × Angle) := Complex.I *
    Complex.ofReal (Real.pi*ξ^2*subleadingTensorSquare (subleadingAngle z.1 z.2))
  have hc : Continuous f := by
    have h := continuous_subleadingTensorSquare
    unfold f subleadingAngle
    fun_prop
  have hb : ∃ B : ℝ, ∀ z, ‖f z‖ ≤ B :=
    by simpa using isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨fun b a => f (b,a), hc.measurable, max 0 hb.choose, le_max_left _ _,
    fun b a => (hb.choose_spec _).trans (le_max_right _ _)⟩

def subleadingApproximationFibre (c : Constants) (A : CollisionData) {ξ : ℝ} (hξ : 0 < ξ) :
    BoundedFibreKernel Angle :=
  let S := subleadingElasticFibreSeries (subleadingElasticFibre c A hξ)
  let T := subleadingTensorFibre ξ
  ⟨subleadingApproximation c A ξ, S.measurable.add T.measurable,
    S.bound + T.bound, add_nonneg S.bound_nonneg T.bound_nonneg,
    fun b a => (norm_add_le (S.value b a) (T.value b a)).trans
      (add_le_add (S.entry_le b a) (T.entry_le b a))⟩

private theorem rotation_pairing (K : BoundedFibreKernel Angle) (R : VacancyRotation)
    (hK : ∀ b a, K.value (angleIsometry R.val b) (angleIsometry R.val a) = K.value b a)
    (u v : Test) :
    subleadingPairing K.value (u.comp (subleadingAngleRotation R))
      (v.comp (subleadingAngleRotation R)) = subleadingPairing K.value u v := by
  let F (b a : Angle) := conj (v b) * K.value b a * u a
  have hm : Measurable (Function.uncurry F) :=
    (((Complex.continuous_conj.comp v.continuous).measurable.comp measurable_fst).mul
      K.measurable).mul (u.continuous.measurable.comp measurable_snd)
  have hp := angleIsometry_measurePreserving R.val
  have h (g : Angle → ℂ) (hg : AEStronglyMeasurable g phaseTwo) :
      (∫ b, g b ∂phaseTwo) = ∫ b, g (angleIsometry R.val b) ∂phaseTwo := by
    simpa only [hp.map_eq] using integral_map (μ := phaseTwo) hp.measurable.aemeasurable
      (f := g) (by rw [hp.map_eq]; exact hg)
  have hout := h (fun b => ∫ a, F b a ∂phaseTwo) hm.aestronglyMeasurable.integral_prod_right'
  refine Eq.trans ?_ hout.symm
  apply integral_congr_ae
  filter_upwards with b
  rw [h (F (angleIsometry R.val b)) (hm.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with a
  dsimp only [F]
  rw [hK]
  rfl

private def angularTest : Test →L[ℂ] Lp ℂ 2 phaseTwo := ContinuousMap.toLp 2 phaseTwo ℂ

private theorem angularTest_ae (u : Test) : ⇑(angularTest u) =ᵐ[phaseTwo] u :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) phaseTwo u

private theorem pairing_operator (K : BoundedFibreKernel Angle) (u v : Test) :
    ⟪angularTest v,K.operator phaseTwo (angularTest u)⟫_ℂ = subleadingPairing K.value u v := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [angularTest_ae v, K.operator_ae_eq phaseTwo (angularTest u)] with b hv hK
  rw [RCLike.inner_apply', hv, hK, K.act_congr_ae phaseTwo (angularTest_ae u)]
  simp only [BoundedFibreKernel.act, mul_assoc, integral_const_mul]

private def innerTest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L R : Test →L[ℂ] E) : Form :=
  ((ContinuousLinearMap.compL ℂ Test E ℂ).flip R).comp ((innerSL ℂ).comp L)

namespace SmoothMixedCollision
variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

/-- Difference between the full transition and the elastic series plus
the tensor Gram coefficient. The incident and tested vectors use the
same unit-rest copy of the two-body angular space. -/
def subleadingResidual {ξ : ℝ} (hξ : 0 < ξ) (u v : Angle → ℂ) : ℂ :=
  let P := physicalRestCentre c ⟨ξ,hξ⟩
  let G := fixedTotalRestGroup P P.property (D.groups P)
  (⟪subleadingRest v, G.U 1 (subleadingRest u)⟫_ℂ -
    ⟪subleadingRest v, subleadingRest u⟫_ℂ) / Complex.I -
      subleadingPairing (subleadingApproximation c A ξ) u v

private def residualForm {ξ : ℝ} (hξ : 0 < ξ) : Form :=
  let P := physicalRestCentre c ⟨ξ,hξ⟩
  let G := fixedTotalRestGroup P P.property (D.groups P)
  let J := subleadingInjection.comp angularTest
  let K := (subleadingApproximationFibre c A hξ).operator phaseTwo
  Complex.I⁻¹ • (innerTest J ((unitaryOp (G.U 1)).comp J) - innerTest J J) -
    innerTest angularTest (K.comp angularTest)

private theorem residualForm_apply {ξ : ℝ} (hξ : 0 < ξ) (u v : Test)
    (hu : symmetricAngle u) (hv : symmetricAngle v) :
    D.residualForm hξ v u = D.subleadingResidual hξ u v := by
  let P := physicalRestCentre c ⟨ξ,hξ⟩
  let G := fixedTotalRestGroup P P.property (D.groups P)
  let K := subleadingApproximationFibre c A hξ
  change Complex.I⁻¹ * (⟪subleadingInjection (angularTest v),
      G.U 1 (subleadingInjection (angularTest u))⟫_ℂ -
      ⟪subleadingInjection (angularTest v),subleadingInjection (angularTest u)⟫_ℂ) -
      ⟪angularTest v,K.operator phaseTwo (angularTest u)⟫_ℂ = _
  rw [pairing_operator, subleadingInjection_eq_rest hu (angularTest_ae u),
    subleadingInjection_eq_rest hv (angularTest_ae v), mul_comm Complex.I⁻¹, ← div_eq_mul_inv]
  rfl

/-- Extract the scalar residual transfer function from its two L¹ bounds. -/
theorem subleadingResidual_kernel {x : Realized c} {p : Packets x}
    (h : FullCollisionCoreBounds p (adjusted A D.adjustment))
    (g : GeneratorLaw p (adjusted A D.adjustment) true) {ξ C : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C)
    (hbound : ∀ u v : Angle → ℂ, symmetricAngle u → symmetricAngle v →
      ‖D.subleadingResidual hξ u v‖ ≤ C * (∫ b, ‖v b‖ ∂phaseTwo) * (∫ a, ‖u a‖ ∂phaseTwo)) :
    ∃ F : ℝ → ℂ, Measurable F ∧ (∀ r, ‖F r‖ ≤ C) ∧ (∀ r, F r = F (1-r)) ∧
      ∀ u v : Angle → ℂ, symmetricAngle u → symmetricAngle v →
        subleadingPairing (fun b a => F (subleadingAngle b a)) u v = D.subleadingResidual hξ u v := by
  have h₁ (u v : Test) (hu : symmetricAngle u) (hv : symmetricAngle v) :
      ‖D.residualForm hξ v u‖ ≤ C * (∫ b, ‖v b‖ ∂phaseTwo) * (∫ a, ‖u a‖ ∂phaseTwo) :=
    (D.residualForm_apply hξ u v hu hv) ▸ hbound u v hu hv
  have h₂ (R : VacancyRotation) (u v : Test) (hu : symmetricAngle u) (hv : symmetricAngle v) :
      D.residualForm hξ (v.comp (subleadingAngleRotation R)) (u.comp (subleadingAngleRotation R)) =
        D.residualForm hξ v u := by
    rw [D.residualForm_apply hξ _ _ (symmetricAngle_rotation R u hu) (symmetricAngle_rotation R v hv),
      D.residualForm_apply hξ _ _ hu hv]
    have h0 := D.scalarTest_rotation h g hξ 0 R u v hu hv
    have h1 := D.scalarTest_rotation h g hξ 1 R u v hu hv
    dsimp only at h0 h1
    rw [BoundedInteraction.Group.zero, BoundedInteraction.Group.zero] at h0
    dsimp only [subleadingResidual]
    rw [h0,h1]
    exact congrArg (_ - ·) (rotation_pairing (subleadingApproximationFibre c A hξ)
      R (subleadingApproximation_isometry c A ξ R.val) u v)
  obtain ⟨F,hF,hb,he,hrep⟩ := exists_subleadingRepresentation _ hC h₁ h₂
  refine ⟨F,hF,hb,he, fun u v hu hv => ?_⟩
  exact (hrep ⟨u,hu.1⟩ ⟨v,hv.1⟩ hu hv).trans (D.residualForm_apply hξ _ _ hu hv)

end SmoothMixedCollision
end QG.Scalar.Scattering
