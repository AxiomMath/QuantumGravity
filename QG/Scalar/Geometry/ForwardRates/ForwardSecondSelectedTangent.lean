import QG.Scalar.Geometry.ForwardRates.ForwardLowerUniformInverse
import QG.Scalar.Geometry.Radial.Regularity.RadialHighSelectedTangentJets

/-! The order-two selected auxiliary tangent from the compactly tested
mixed stationary load and the existing uniform inverse. -/

noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private includeCompactWeak dense_includeCompactWeak from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

private def orderTwoSlots (v : AuxiliarySlot → ScalarCompletion 6) : AuxiliarySlot → ScalarCompletion 2 :=
  fun q => dirichletForget (by decide : 2 ≤ 6) (v q)

private theorem orderTwoSlots_forget (v : AuxiliarySlot → ScalarCompletion 6) :
    forwardStrongForget (orderTwoSlots v) = strongAuxiliaryForget v := by
  apply PiLp.ext
  intro q
  change dirichletForget (Nat.zero_le 2) (dirichletForget (by decide : 2 ≤ 6) (v q)) =
    dirichletForget (Nat.zero_le 6) (v q)
  refine (dense_scalar 6).induction_on (v q)
    (isClosed_eq ((dirichletForget _).continuous.comp (dirichletForget _).continuous) (dirichletForget _).continuous) ?_
  intro f
  simp

/-- A compactly tested mixed load estimate in `ScalarCompletion 2` suffices for the
physical selected auxiliary tangent in `ScalarCompletion 2`, via the existing inverse.
Only derivatives at the centre of smooth free rays enter the load premise. -/
theorem continuation_selected_tangent_orderTwo_norm_of_mixed_load
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {B : ℝ} (hB : 0 ≤ B)
    (hLoad : ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∃ L : AuxiliarySlot → ScalarCompletion 2, ‖L‖ ≤ B * xNorm 2 w ∧
        ∀ test : TestAux, compactAux test → HasDerivAt
          (fun z : ℝ => weakVariation units (A.y t + z • w) (A.a t) (testAux test))
          ⟪forwardStrongForget L, includeWeakAux test⟫_ℝ 0) :
    ∃ D ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∀ v : AuxiliarySlot → ScalarCompletion 6,
      (∀ q x, HasDerivAt (fun s : ℝ => auxiliarySlot (A.solve t (A.y t + s • w)) q x)
        (auxiliarySlot (nativeAuxiliaryIncrement v) q x) 0) →
      ∃ u : AuxiliarySlot → ScalarCompletion 2, ‖u‖ ≤ D * xNorm 2 w ∧
        ∀ q : AuxiliarySlot, ⇑(dirichletValue 0 (u q)) = auxiliarySlot (nativeAuxiliaryIncrement v) q := by
  obtain ⟨C,hC,hInv⟩ := radial_forward_lower_hessian_inverse_on_compact A hK (m := 2) (by decide)
  obtain ⟨R,hR,_,_,_,_,hSix⟩ := continuation_selected_stationary_first_variation A hK
  refine ⟨C * B, mul_nonneg hC hB, fun t ht w hw v hv => ?_⟩
  let τ : K := ⟨t,ht⟩
  obtain ⟨T,hT,hTC⟩ := hInv t ht
  obtain ⟨G,Z,S,L,hG,_,hS,_,_,_,hRay⟩ := hSix τ
  obtain ⟨hSel,hDer,_,hTest⟩ := hRay w hw
  obtain ⟨b,hb,hLoadb⟩ := hLoad t ht w hw
  let v₀ := -(S.symm (L (coordinates 6 w)))
  have hCent (q : AuxiliarySlot) : ContDiff ℝ 4 (auxiliarySlot (A.a t) q) :=
    ((A.lift t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ q)).1 4
  have hVal (q : AuxiliarySlot) : ⇑(dirichletValue 0 (orderTwoSlots v₀ q)) =
      auxiliarySlot (nativeAuxiliaryIncrement v) q := by
    have hEq : ⇑(dirichletValue 0 (orderTwoSlots v₀ q)) = auxiliarySlot (nativeAuxiliaryIncrement v₀) q := by
      rw [nativeAuxiliaryIncrement_slot]
      rfl
    rw [hEq]
    funext x
    exact (radial_selected_auxiliary_jet_derivative hDer hCent hSel q [] (by simp) x).unique (hv q x)
  have hSixOp (u : AuxiliarySlot → ScalarCompletion 6) :
      strongAuxiliaryForget (S u) =
        weakHessianOperator (continuationCentreHessianCoefficients A t) (strongAuxiliaryForget u) := by
    rw [← ContinuousLinearEquiv.coe_coe S, hS]
    exact continuationCentre_phaseSixResidual_verticalDerivative A τ one_ne_zero hR G hG u
  have hLoadId : forwardStrongForget b = strongAuxiliaryForget (L (coordinates 6 w)) := by
    apply ext_inner_right ℝ
    intro test
    refine dense_includeCompactWeak.induction_on test
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro test
    change ⟪forwardStrongForget b, includeWeakAux test.val⟫_ℝ =
      ⟪strongAuxiliaryForget (L (coordinates 6 w)), includeWeakAux test.val⟫_ℝ
    exact (hLoadb test.val test.property).unique (hTest test.val test.property)
  have hVload : T (orderTwoSlots v₀) = -b := by
    apply forwardStrongForget_injective
    rw [hT,orderTwoSlots_forget]
    dsimp only [v₀]
    rw [← hSixOp]
    simp only [map_neg, ContinuousLinearEquiv.apply_symm_apply, hLoadId]
  have hVprice : orderTwoSlots v₀ = -(T.symm b) := by
    have he := congrArg T.symm hVload
    simpa only [ContinuousLinearEquiv.symm_apply_apply, map_neg] using he
  refine ⟨orderTwoSlots v₀, ?_, hVal⟩
  rw [hVprice, norm_neg, mul_assoc]
  exact ((T.symm.toContinuousLinearMap.le_opNorm b).trans
    (mul_le_mul_of_nonneg_right hTC (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left hb hC)

end QG.Scalar.Geometry.Dirichlet
