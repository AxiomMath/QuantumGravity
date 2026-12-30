import QG.Scalar.Scattering.Products.OrderedRawResponse
import QG.Scalar.Scattering.Products.OrderedRecover
import QG.Scalar.Scattering.Products.OrderedRecursion
import QG.Scalar.Scattering.Products.OrderedRemoval

/-! Tensor recovery of divided coefficients from the two raw commutation laws. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

/-- The raw single and pair removal identities determine the nonempty divided
coefficients by contraction of the tensor response and finite-occupation recovery. -/
theorem orderedResponseRecover {H : Hilbert} (S : Sectors H) (T : Op H) (N : ℕ)
    {n : ℕ} (X : Fin n → Op H) (u r : Fin n → H.E) {a b : Finset (Fin n) → H.E}
    (ha : a ∅ = S.vac)
    (hp : ∀ A i, (∀ j ∈ A, i < j) → a (insert i A) = X i (a A))
    (hb : ∀ A, ∑ U ∈ A.powerset, ⟪S.vac,a U⟫_ℂ • b (A \ U) = a A)
    (hlow : ∀ A, b A ∈ orderedLow S N)
    (h1 : ∀ h A i, orderedLower S N h (X i (a A)) =
      X i (orderedLower S N h (a A)) + orderedRemoval S T N h (u i) (r i) (a A))
    (h2 : ∀ h A i j, X i (orderedRemoval S T N h (u j) (r j) (a A)) =
      orderedRemoval S T N h (u j) (r j) (X i (a A)) +
        orderedMerge S T h (r i) (r j) (a A)) :
    ∀ A, A ≠ ∅ → b A = orderedRecover S N (orderedTensorResponse (H := H)
      (Complex.I • orderedCrossing S T N) (-(orderedOpening S T).adjoint) u r b A) := by
  intro A hA
  refine (orderedRecover_eq S (hlow A) (orderedDivision_orthogonal S.vac_unit ha hb A hA)
    _ ?_).symm
  intro h
  let L := (orderedLower S N h).toLinearMap
  let D (i : Fin n) := (orderedRemoval S T N h (u i) (r i)).toLinearMap
  let B (i j : Fin n) := (orderedMerge S T h (r i) (r j)).toLinearMap
  have hRaw : ∀ U, L (a U) = orderedResponse D B a U := by
    refine orderedRawResponse (fun i => (X i).toLinearMap) D B L ?_ hp
      (fun U i _ => h1 h U i) (fun U i _ j => h2 h U i j) ?_
    · change orderedLower S N h (a ∅) = 0
      rw [ha, orderedLower_vac]
    · intro U i _ j k
      change X i (orderedMerge S T h (r j) (r k) (a U)) =
        orderedMerge S T h (r j) (r k) (X i (a U))
      rw [orderedMerge_apply, orderedMerge_apply, map_smul]
  change L (b A) = _
  rw [orderedDivision_response L D B S.vac_unit ha hb hRaw A, orderedResponse,
    orderedTensorResponse, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [D, B, ContinuousLinearMap.coe_coe, orderedRemoval, orderedMerge,
    ContinuousLinearMap.comp_apply, add_apply, smul_apply, neg_apply, orderedInsert_apply,
    map_sum, map_add]

end QG.Scalar.Scattering
