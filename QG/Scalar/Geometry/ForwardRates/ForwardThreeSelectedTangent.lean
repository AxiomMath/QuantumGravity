import QG.Scalar.Geometry.ForwardRates.ForwardThreeResidual
import QG.Scalar.Geometry.Radial.Regularity.RadialHighSelectedTangentJets

/-! The derivative of the actual selected entrance with its lower Dirichlet price. -/

noncomputable section
open Filter MeasureTheory Set Metric ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

open private compactAuxSubmodule includeCompactWeak dense_includeCompactWeak from
  QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

private def lowerSlots (v : AuxiliarySlot → ScalarCompletion 6) : AuxiliarySlot → ScalarCompletion 3 :=
  fun q => dirichletForget (by decide : 3 ≤ 6) (v q)

private theorem lowerSlots_forget (v : AuxiliarySlot → ScalarCompletion 6) :
    forwardStrongForget (lowerSlots v) = strongAuxiliaryForget v := by
  apply PiLp.ext
  intro q
  change dirichletForget (Nat.zero_le 3) (dirichletForget (by decide : 3 ≤ 6) (v q)) =
    dirichletForget (Nat.zero_le 6) (v q)
  refine (dense_scalar 6).induction_on (v q)
    (isClosed_eq ((dirichletForget _).continuous.comp (dirichletForget _).continuous) (dirichletForget _).continuous) ?_
  intro f
  simp

private theorem lowerSlots_value (v : AuxiliarySlot → ScalarCompletion 6) (q : AuxiliarySlot) :
    ⇑(dirichletValue 1 (lowerSlots v q)) = auxiliarySlot (nativeAuxiliaryIncrement v) q := by
  rw [nativeAuxiliaryIncrement_slot]
  change ⇑(dirichletValue 1 (dirichletForget (by decide : 3 ≤ 6) (v q))) = _
  rfl

/-- The true selected auxiliary tangent, restricted from order six, has a compact-date
linear estimate in the free order-three energy norm. -/
theorem continuation_selected_tangent_orderThree_norm
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∀ v : AuxiliarySlot → ScalarCompletion 6,
      (∀ q x, HasDerivAt (fun s : ℝ => auxiliarySlot (A.solve t (A.y t + s • w)) q x)
        (auxiliarySlot (nativeAuxiliaryIncrement v) q x) 0) →
      ∃ u : AuxiliarySlot → ScalarCompletion 3, ‖u‖ ≤ B * xNorm 3 w ∧
        ∀ q : AuxiliarySlot, ⇑(dirichletValue 1 (u q)) = auxiliarySlot (nativeAuxiliaryIncrement v) q := by
  obtain ⟨r,hr,F,hF,hPhys⟩ := continuationCentre_phaseThreeUniformResidual_on_compact A hK 1
  obtain ⟨B,hB,hNorm⟩ := hF.bounds
  obtain ⟨C,hC,hInv⟩ := radial_forward_lower_hessian_inverse_on_compact A hK (m := 3) (by decide)
  obtain ⟨R,hR,_,_,_,_,hSix⟩ := continuation_selected_stationary_first_variation A hK
  refine ⟨C * B, mul_nonneg hC hB, fun t ht w hw v hv => ?_⟩
  let τ : K := ⟨t,ht⟩
  obtain ⟨T,hT,hTC⟩ := hInv t ht
  obtain ⟨G,Z,S,L,hG,_,hS,_,_,_,hRay⟩ := hSix τ
  obtain ⟨hSel,hDer,_,hTest⟩ := hRay w hw
  let v₀ := -(S.symm (L (coordinates 6 w)))
  have hCent (q : AuxiliarySlot) : ContDiff ℝ 4 (auxiliarySlot (A.a t) q) :=
    ((A.lift t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ q)).1 4
  have hValue (q : AuxiliarySlot) : ⇑(dirichletValue 1 (lowerSlots v₀ q)) =
      auxiliarySlot (nativeAuxiliaryIncrement v) q := by
    rw [lowerSlots_value]
    funext x
    exact (radial_selected_auxiliary_jet_derivative hDer hCent hSel q [] (by simp) x).unique (hv q x)
  have hSixOp (u : AuxiliarySlot → ScalarCompletion 6) :
      strongAuxiliaryForget (S u) =
        weakHessianOperator (continuationCentreHessianCoefficients A t) (strongAuxiliaryForget u) := by
    rw [← ContinuousLinearEquiv.coe_coe S, hS]
    exact continuationCentre_phaseSixResidual_verticalDerivative A τ one_ne_zero hR G hG u
  let line (s : ℝ) : StrongPhaseThreeParameter := (s • coordinates 3 w, 0)
  let p : StrongPhaseThreeParameter := (coordinates 3 w, 0)
  let D := fderiv ℝ (F τ) 0
  let b := D p
  have hD : HasFDerivAt (F τ) D 0 :=
    ((hF.smooth τ).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableAt_one.hasFDerivAt
  have hLine : HasDerivAt line p 0 := by
    simpa only [line,p,one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 3 w)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : AuxiliarySlot → ScalarCompletion 3))
  have hLine₀ : line 0 = 0 := by simp [line]
  have hLineR : ∀ᶠ s in 𝓝 0, line s ∈ ball (0 : StrongPhaseThreeParameter) r :=
    hLine.continuousAt (hLine₀.symm ▸ ball_mem_nhds _ hr)
  have hLoad : forwardStrongForget b = strongAuxiliaryForget (L (coordinates 6 w)) := by
    apply ext_inner_right ℝ
    intro test
    refine dense_includeCompactWeak.induction_on test
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro test
    let ℓ : (AuxiliarySlot → ScalarCompletion 3) →L[ℝ] ℝ :=
      (innerSL ℝ (includeWeakAux test.val)).comp forwardStrongForget
    have hD' : HasFDerivAt (F τ) D (line 0) := hLine₀.symm ▸ hD
    have h := ℓ.hasFDerivAt.comp_hasDerivAt 0 (hD'.comp_hasDerivAt 0 hLine)
    have h' : HasDerivAt (fun s => ⟪forwardStrongForget (F τ (line s)), includeWeakAux test.val⟫_ℝ)
        ⟪forwardStrongForget b, includeWeakAux test.val⟫_ℝ 0 := by
      convert h using 1
      · funext s
        exact real_inner_comm _ _
      · exact real_inner_comm _ _
    refine (h'.congr_of_eventuallyEq ?_).unique (hTest test.val test.property)
    filter_upwards [hLineR] with s hs
    have hy := (A.lift t).2.1
    have hY : SmoothEnergy (A.y t + s • w) := fun n => x_add (hy n) (x_smul s (hw n))
    have hcoord : coordinates 3 (A.y t) + (line s).1 = coordinates 3 (A.y t + s • w) := by
      rw [coordinates_add (hy 3) (x_smul s (hw 3)), coordinates_smul s (hw 3)]
    have hFixed : forwardAuxiliary 0 (A.a t) (line s).2 = A.a t := by
      simp [line, forwardAuxiliary, Pi.zero_def]
    have he := (hPhys τ).2.2 (line s) hs (A.y t + s • w) hY hcoord test.val test.property
    rw [hFixed] at he
    exact he.symm
  have hVload : T (lowerSlots v₀) = -b := by
    apply forwardStrongForget_injective
    rw [hT, lowerSlots_forget]
    dsimp only [v₀]
    rw [← hSixOp]
    simp only [map_neg, ContinuousLinearEquiv.apply_symm_apply, hLoad]
  have hVprice : lowerSlots v₀ = -(T.symm b) := by
    have he := congrArg T.symm hVload
    simpa only [ContinuousLinearEquiv.symm_apply_apply, map_neg] using he
  have hDB : ‖D‖ ≤ B := by
    have H := hNorm τ 0 (mem_ball_self hr) 1 le_rfl
    rwa [iteratedFDerivWithin_of_isOpen _ isOpen_ball (mem_ball_self hr), norm_iteratedFDeriv_one] at H
  have hp : ‖p‖ ≤ xNorm 3 w := by simpa [p,Prod.norm_def] using coordinates_norm_le_xNorm (hw 3)
  refine ⟨lowerSlots v₀, ?_, hValue⟩
  rw [hVprice, norm_neg, mul_assoc]
  exact ((T.symm.toContinuousLinearMap.le_opNorm b).trans
    (mul_le_mul_of_nonneg_right hTC (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left
    ((D.le_opNorm p).trans (mul_le_mul hDB hp (norm_nonneg _) hB)) hC)

/-- The order-three auxiliary estimate supplies bounded values and all four positive
ordered gradient words of the same physical tangent. -/
theorem continuation_selected_tangent_orderThree_jets
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∀ v : AuxiliarySlot → ScalarCompletion 6,
      (∀ q x, HasDerivAt (fun s : ℝ => auxiliarySlot (A.solve t (A.y t + s • w)) q x)
        (auxiliarySlot (nativeAuxiliaryIncrement v) q x) 0) →
      ∀ q : AuxiliarySlot,
        let f := auxiliarySlot (nativeAuxiliaryIncrement v) q
        (∀ x, ‖f x‖ ≤ B * xNorm 3 w) ∧
        ∀ l : List Axis, 0 < l.length → l.length ≤ 4 →
          MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ B * xNorm 3 w := by
  classical
  obtain ⟨B,hB,hV⟩ := continuation_selected_tangent_orderThree_norm A hK
  let G (a : List Axis) (h₁ : 0 < a.length) (h₂ : a.length ≤ 4) :=
    ‖threeScalarDerivativeTwo a h₁ h₂‖
  let E (a : Orders 4) : ℝ :=
    if h : 0 < (List.ofFn a.2).length then
      G (List.ofFn a.2) h (by simpa using Nat.le_of_lt_succ a.1.2) else 0
  have hE (a : Orders 4) : 0 ≤ E a := by
    dsimp only [E]
    split
    · exact (threeScalarDerivativeTwo _ _ _).opNorm_nonneg
    · rfl
  let D := ‖dirichletValue 1‖ + ∑ a : Orders 4, E a
  have hD : 0 ≤ D := add_nonneg (dirichletValue 1).opNorm_nonneg (Finset.sum_nonneg fun a _ => hE a)
  refine ⟨D * B, mul_nonneg hD hB, fun t ht w hw v hv q => ?_⟩
  obtain ⟨u,hu,hValue⟩ := hV t ht w hw v hv
  have huq := (norm_le_pi_norm u q).trans hu
  have hVal : ‖dirichletValue 1‖ ≤ D :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hE a)
  have hf := continuation_selected_tangent_smooth A t w hw v hv q
  refine ⟨fun x => ?_, fun l hl hl' => ?_⟩
  · rw [← hValue q, mul_assoc]
    exact ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans
      ((dirichletValue 1).le_opNorm _)).trans
      (mul_le_mul hVal huq (norm_nonneg _) hD)
  · let Q := threeScalarDerivativeTwo l hl hl'
    have hEq := threeScalarDerivativeTwo_smooth l hl hl' (u q)
      (by rw [hValue q]; exact hf)
    rw [hValue q] at hEq
    have hM : MemLp (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement v) q) l) 2 volume :=
      (Lp.memLp (Q (u q))).ae_eq hEq
    refine ⟨hM, ?_⟩
    have hQ : ‖Q‖ ≤ D := by
      let a : Orders 4 := ⟨⟨l.length,Nat.lt_succ_of_le hl'⟩,l.get⟩
      have hl₀ : l ≠ [] := by
        intro he
        simp [he] at hl
      have he : ‖Q‖ = E a := by simp [Q,a,E,G,hl₀]
      rw [he]
      exact (Finset.single_le_sum (fun a _ => hE a) (Finset.mem_univ a)).trans
        (le_add_of_nonneg_left (dirichletValue 1).opNorm_nonneg)
    change ⇑(Q (u q)) =ᵐ[volume] _ at hEq
    rw [← toReal_eLpNorm, ← eLpNorm_congr_ae hEq, ← Lp.norm_def, mul_assoc]
    exact (Q.le_opNorm _).trans (mul_le_mul hQ huq (norm_nonneg _) hD)

end QG.Scalar.Geometry.Dirichlet
