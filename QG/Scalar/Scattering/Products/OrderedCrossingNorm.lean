import QG.Scalar.Scattering.Products.OrderedCrossing
import QG.Scalar.Scattering.Products.OrderedFrameExtension
import QG.Scalar.Scattering.Products.OrderedAxis

/-! Operator bounds for the two terms of the crossed response. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open ContinuousLinearMap (adjoint adjoint_adjoint adjoint_comp comp_apply id_apply opNorm_comp_le)
open private config_total from QG.Boson.Removal.Extension
open private opening_insert_adjoint orderedLeg_symm tensorMap_ext crossingSplit
  from QG.Scalar.Scattering.Products.OrderedCrossing
open private orderedPower_one_norm from QG.Scalar.Scattering.Products.OrderedAxis

private theorem insert_norm_le {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) :
    ‖orderedInsert (F := F) x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  rw [orderedInsert_apply, orderedPure_norm]

namespace OrderedVertex

variable {H : Hilbert} {c : Constants} {S : Sectors H} {A : Shear c} {T : Op H}

/-- The merged contraction is controlled by the norm of the opened incident vector. -/
theorem merge_norm (hT : OrderedVertex S A T) (r : realFrameSpace) :
    ‖(orderedOpening S T).adjoint ∘L orderedInsert (orderedPower S 1 r)‖ ≤
      2 * ‖orderedOpening S T (orderedPower S 1 r)‖ := by
  let Λ := orderedOpening S T
  let e := orderedPower S 1
  let L := Λ.adjoint ∘L orderedInsert (e r)
  let w := Λ (e r)
  have hAdj : L.adjoint = (orderedInsert (e r)).adjoint ∘L Λ := by
    simp only [L, adjoint_comp, adjoint_adjoint]
  have hTest (h : realFrameSpace) :
      L.adjoint (e h) = (orderedInsert (e h)).adjoint w := by
    rw [hAdj, comp_apply]
    change (orderedInsert (orderedPower S 1 r)).adjoint
        (orderedOpening S T (orderedPower S 1 h)) =
      (orderedInsert (orderedPower S 1 h)).adjoint (orderedOpening S T (orderedPower S 1 r))
    rw [opening_insert_adjoint hT h r, opening_insert_adjoint hT r h, orderedLeg_symm A h r]
  have hBound (h : realFrameSpace) : ‖L.adjoint (e h)‖ ≤ ‖w‖ * ‖h‖ := by
    rw [hTest]
    calc
      _ ≤ ‖(orderedInsert (e h)).adjoint‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖orderedInsert (e h)‖ * ‖w‖ := by rw [adjoint.norm_map]
      _ ≤ ‖e h‖ * ‖w‖ := mul_le_mul_of_nonneg_right (insert_norm_le _) (norm_nonneg _)
      _ = _ := by rw [orderedPower_one_norm S h, mul_comm]
  obtain ⟨D, hD, hSupport, hNorm⟩ := orderedFrameExtension S (fun h => L.adjoint (e h))
    (fun u v => by
      change L.adjoint (orderedPower S 1 (u + v)) = _
      rw [orderedPower_add, map_add])
    (fun t u => by
      change L.adjoint (orderedPower S 1 (t • u)) = _
      rw [orderedPower_smul, pow_one, map_smul, Complex.coe_smul]) (norm_nonneg w) hBound
  have hEq : D = L.adjoint := by
    apply onTotal (config_total S)
    intro u
    change D (S.expVec (configuration u)) = L.adjoint (S.expVec (configuration u))
    calc
      _ = D (e u) := (hSupport _).symm
      _ = L.adjoint (e u) := hD u
      _ = _ := by
        simp only [hAdj, Λ, comp_apply, e, orderedPower, orderedOpening, hT.input]
  rw [hEq, adjoint.norm_map] at hNorm
  exact hNorm

set_option maxHeartbeats 600000 in
/-- At fixed split cutoff, the opened incident vector uniformly controls the crossed response. -/
theorem crossing_norm (hT : OrderedVertex S A T) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : realFrameSpace,
      ‖orderedCrossing S T N ∘L orderedInsert (orderedPower S 1 r)‖ ≤
        C * ‖orderedOpening S T (orderedPower S 1 r)‖ := by
  let K := crossingSplit S N
  refine ⟨3 * ‖K‖, mul_nonneg (by norm_num) (norm_nonneg K), ?_⟩
  intro r
  let I := ContinuousLinearMap.id ℂ H.E
  let Λ := orderedOpening S T
  let e := orderedPower S 1 r
  let w := Λ e
  let L := Λ.adjoint ∘L orderedInsert e
  let U := orderedUnassociate (E := H.E) (F := H.E) (G := H.E)
  have hFirst : orderedTensorMap Λ I ∘L orderedInsert e = orderedInsert w := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [comp_apply, orderedInsert_apply, orderedTensorMap_pure, I, id_apply, w]
  have hSecond :
      orderedTensorMap Λ.adjoint I ∘L orderedAssociate ∘L orderedInsert e =
        orderedTensorMap L I := by
    apply tensorMap_ext
    intro u v
    simp only [comp_apply, orderedInsert_apply, orderedAssociate_pure, orderedTensorMap_pure, L]
  have hCross :
      orderedCrossing S T N ∘L orderedInsert e =
        (orderedTensorMap I K.adjoint ∘L U) ∘L orderedInsert w - orderedTensorMap L I ∘L K := by
    apply ContinuousLinearMap.ext
    intro v
    change orderedTensorMap I K.adjoint (U (orderedTensorMap Λ I (orderedInsert e v))) -
        orderedTensorMap Λ.adjoint I (orderedAssociate (orderedTensorMap I K (orderedInsert e v))) =
      orderedTensorMap I K.adjoint (U (orderedInsert w v)) - orderedTensorMap L I (K v)
    have hFirst' : orderedTensorMap Λ I (orderedInsert e v) = orderedInsert w v :=
      DFunLike.congr_fun hFirst v
    have hInterchange : orderedTensorMap I K (orderedInsert e v) = orderedInsert e (K v) := by
      simp only [orderedInsert_apply, orderedTensorMap_pure, I, id_apply]
    have hSecond' :
        orderedTensorMap Λ.adjoint I (orderedAssociate (orderedInsert e (K v))) =
          orderedTensorMap L I (K v) := DFunLike.congr_fun hSecond (K v)
    rw [hFirst', hInterchange, hSecond']
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hIK : ‖orderedTensorMap I K.adjoint‖ ≤ ‖K‖ := by
    refine (orderedTensorMap_norm_le I K.adjoint).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hI
  have hUnassociate : ‖orderedTensorMap I K.adjoint ∘L U‖ ≤ ‖K‖ :=
    (opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) orderedUnassociate_norm_le).trans hIK)
  have hOpen : ‖(orderedTensorMap I K.adjoint ∘L U) ∘L orderedInsert w‖ ≤ ‖K‖ * ‖w‖ :=
    (opNorm_comp_le _ _).trans
      (mul_le_mul hUnassociate (insert_norm_le _) (norm_nonneg _) (norm_nonneg K))
  have hMerge : ‖orderedTensorMap L I ∘L K‖ ≤ (2 * ‖w‖) * ‖K‖ := by
    refine (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (orderedTensorMap_norm_le L I).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hI).trans (hT.merge_norm r))
  rw [hCross]
  calc
    _ ≤ ‖(orderedTensorMap I K.adjoint ∘L U) ∘L orderedInsert w‖ +
        ‖orderedTensorMap L I ∘L K‖ :=
      norm_sub_le ((orderedTensorMap I K.adjoint ∘L U) ∘L orderedInsert w) (orderedTensorMap L I ∘L K)
    _ ≤ ‖K‖ * ‖w‖ + (2 * ‖w‖) * ‖K‖ := add_le_add hOpen hMerge
    _ = 3 * ‖K‖ * ‖w‖ := by ring

end OrderedVertex

end QG.Scalar.Scattering
