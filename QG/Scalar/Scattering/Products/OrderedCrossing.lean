import QG.Scalar.Scattering.Products.OrderedVertex
import QG.Scalar.Scattering.Products.OrderedAssociate
import QG.Scalar.Scattering.Products.OrderedLower

/-! The bounded tensor operation for the crossed one-leg response. -/

noncomputable section

open UniformSpace
open scoped ComplexConjugate InnerProductSpace TensorProduct

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} {c : Constants}

private def crossingSplit (S : Sectors H) (N : ℕ) : H.E →L[ℂ] OrderedTensor H.E H.E :=
  ∑ k ∈ Finset.range (N+1), orderedSplit S 1 k

private theorem orderedLower_eq_crossingSplit (S : Sectors H) (N : ℕ) (h : realFrameSpace) :
    orderedLower S N h = (orderedInsert (orderedPower S 1 h)).adjoint ∘L crossingSplit S N := by
  ext v
  simp only [orderedLower, crossingSplit, sum_apply, ContinuousLinearMap.comp_apply, map_sum]

/-- Open the incident factor and join one split leg, then subtract the
oppositely ordered contraction. -/
def orderedCrossing (S : Sectors H) (T : Op H) (N : ℕ) :
    OrderedTensor H.E H.E →L[ℂ] OrderedTensor H.E H.E :=
  let I := ContinuousLinearMap.id ℂ H.E
  let Λ := orderedOpening S T
  let K := crossingSplit S N
  orderedTensorMap I K.adjoint ∘L orderedUnassociate ∘L orderedTensorMap Λ I -
    orderedTensorMap Λ.adjoint I ∘L orderedAssociate ∘L orderedTensorMap I K

private theorem opening_insert_adjoint {S : Sectors H} {A : Shear c} {T : Op H}
    (hT : OrderedVertex S A T) (r h : realFrameSpace) :
    (orderedInsert (orderedPower S 1 h)).adjoint (orderedOpening S T (orderedPower S 1 r)) =
      orderedPower S 1 (orderedLeg A r h) := by
  apply eqByTotal (config_total S)
  intro u
  have hSplit :
      (orderedSplit S 1 1).adjoint
        (orderedPure (orderedPower S 1 h) (S.expVec (configuration u))) =
      (orderedSplit S 1 1).adjoint
        (orderedPure (orderedPower S 1 h) (orderedPower S 1 u)) := by
    apply eqByTotal (config_total S)
    intro w
    have hInner :
        ⟪orderedPower S 1 w, S.expVec (configuration u)⟫_ℂ =
          ⟪orderedPower S 1 w, orderedPower S 1 u⟫_ℂ := by
      have he := (orderedPower_exp S 1 u w).trans (orderedPower_inner S 1 u w).symm
      simpa only [inner_conj_symm] using congrArg (fun z : ℂ => conj z) he
    simp only [ContinuousLinearMap.adjoint_inner_right, orderedSplit_exp, orderedPure_inner, hInner]
  rw [ContinuousLinearMap.adjoint_inner_right, orderedInsert_apply, orderedPower_exp]
  calc
    _ = ⟪orderedPure (orderedPower S 1 h) (orderedPower S 1 u),
          orderedOpening S T (orderedPower S 1 r)⟫_ℂ := by
        simp only [orderedOpening, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_left, hSplit]
    _ = (6 / (c.hbar : ℂ)) * A.A r h u := hT.opening r h u
    _ = _ := by
      have hLeg : ⟪u, orderedLeg A r h⟫_ℝ = (6 / c.hbar) * A.A r h u :=
        (real_inner_comm (orderedLeg A r h) u).trans (orderedLeg_inner A r h u)
      rw [hLeg]
      norm_num [Complex.ofReal_div, Complex.ofReal_mul]

private theorem orderedLeg_symm (A : Shear c) (r h : realFrameSpace) :
    orderedLeg A r h = orderedLeg A h r := by
  apply ext_inner_right ℝ
  intro u
  rw [orderedLeg_inner, orderedLeg_inner, A.swap₁ r h u]

private theorem tensorMap_ext
    {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {L R : OrderedTensor E F →L[ℂ] G} (h : ∀ x y, L (orderedPure x y) = R (orderedPure x y)) :
    L = R := by
  ext z
  refine Completion.induction_on z (isClosed_eq L.continuous R.continuous) fun t => ?_
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add a b ha hb => rw [Completion.coe_add, map_add, map_add, ha, hb]

private def crossingAppend {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (v : F) : E →L[ℂ] OrderedTensor E F :=
  orderedSwap ∘L orderedInsert v

private theorem crossingAppend_apply {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (v : F) :
    crossingAppend v x = orderedPure x v := by
  simp only [crossingAppend, ContinuousLinearMap.comp_apply, orderedInsert_apply, orderedSwap_pure]

private theorem crossing_create
    (K : H.E →L[ℂ] OrderedTensor H.E H.E) (h v : H.E) (z : OrderedTensor H.E H.E) :
    (orderedInsert h).adjoint
      (orderedTensorMap (ContinuousLinearMap.id ℂ H.E) K.adjoint
        (orderedUnassociate (orderedPure z v))) =
      K.adjoint (orderedPure ((orderedInsert h).adjoint z) v) := by
  let L : OrderedTensor H.E H.E →L[ℂ] H.E :=
    (orderedInsert h).adjoint ∘L orderedTensorMap (ContinuousLinearMap.id ℂ H.E) K.adjoint ∘L
      orderedUnassociate ∘L crossingAppend v
  let R : OrderedTensor H.E H.E →L[ℂ] H.E :=
    K.adjoint ∘L crossingAppend v ∘L (orderedInsert h).adjoint
  have he : L = R := by
    apply tensorMap_ext
    intro x y
    simp only [L, R, ContinuousLinearMap.comp_apply, crossingAppend_apply, orderedUnassociate_pure,
      orderedTensorMap_pure, ContinuousLinearMap.id_apply, orderedInsert_adjoint, map_smul]
  simpa only [L, R, ContinuousLinearMap.comp_apply, crossingAppend_apply] using
    DFunLike.congr_fun he z

private theorem crossing_contract
    (Λ : H.E →L[ℂ] OrderedTensor H.E H.E) (r h : H.E) (z : OrderedTensor H.E H.E) :
    (orderedInsert h).adjoint
      (orderedTensorMap Λ.adjoint (ContinuousLinearMap.id ℂ H.E)
        (orderedAssociate (orderedPure r z))) =
      (orderedInsert ((orderedInsert r).adjoint (Λ h))).adjoint z := by
  let L : OrderedTensor H.E H.E →L[ℂ] H.E :=
    (orderedInsert h).adjoint ∘L orderedTensorMap Λ.adjoint (ContinuousLinearMap.id ℂ H.E) ∘L
      orderedAssociate ∘L orderedInsert r
  have he : L = (orderedInsert ((orderedInsert r).adjoint (Λ h))).adjoint := by
    apply tensorMap_ext
    intro x y
    simp only [L, ContinuousLinearMap.comp_apply, orderedInsert_apply, orderedAssociate_pure,
      orderedTensorMap_pure, ContinuousLinearMap.id_apply, orderedInsert_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  simpa only [L, ContinuousLinearMap.comp_apply, orderedInsert_apply] using DFunLike.congr_fun he z

namespace OrderedVertex

variable {S : Sectors H} {A : Shear c} {T : Op H}

/-- Contracting the crossed operation against the test leg gives the
finite creation map minus the finite lowering map. -/
theorem crossing (hT : OrderedVertex S A T) (N : ℕ) (r h : realFrameSpace) (v : H.E) :
    (orderedInsert (orderedPower S 1 h)).adjoint
        (orderedCrossing S T N (orderedPure (orderedPower S 1 r) v)) =
      (orderedLower S N (orderedLeg A r h)).adjoint v - orderedLower S N (orderedLeg A r h) v := by
  simp only [orderedCrossing, sub_apply, ContinuousLinearMap.comp_apply, orderedTensorMap_pure,
    ContinuousLinearMap.id_apply, map_sub, crossing_create, crossing_contract,
    opening_insert_adjoint hT r h, opening_insert_adjoint hT h r]
  rw [orderedLeg_symm A h r, orderedLower_eq_crossingSplit,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  simp only [ContinuousLinearMap.comp_apply, orderedInsert_apply]

end OrderedVertex

end QG.Scalar.Scattering
