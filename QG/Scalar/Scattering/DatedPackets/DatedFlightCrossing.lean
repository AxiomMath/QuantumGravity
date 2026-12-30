import QG.Scalar.Scattering.DatedPackets.DatedFlightCount

/-! Coherent pairings of the pure and crossed terms of ordered recovery. -/

noncomputable section
open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

open private recover_power_pair from QG.Scalar.Scattering.Products.OrderedFree
open private crossingSplit crossing_contract from QG.Scalar.Scattering.Products.OrderedCrossing
open private fieldCreate_contract from QG.Scalar.Scattering.Products.FieldCreate
open private orderedLower_split_count from QG.Scalar.Scattering.Products.OrderedLower
open private datedFlight_power_count datedFlight_split_pair_zero from
  QG.Scalar.Scattering.DatedPackets.DatedFlightCount

variable {H : Hilbert} (S : Sectors H)

private theorem datedFlight_recover_pair (N j : ℕ) (hj : j ≤ N) (h : realFrameSpace)
    (z : OrderedTensor H.E H.E) :
    ⟪orderedPower S (j+1) h, orderedRecover S N z⟫_ℂ =
      (((j+1 : ℕ) : ℂ)⁻¹) * ⟪orderedPure (orderedPower S 1 h) (orderedPower S j h), z⟫_ℂ := by
  rw [recover_power_pair, sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · rw [ite_eq_left rfl]
  · intro k _ hk
    rw [ite_eq_right (by omega : j+1 ≠ k+1)]

/-- At a count inside the cutoff, the recovered pure term pairs as the
product of its one-leg and its remaining-leg pairings. -/
theorem datedFlight_pure_pair (N j : ℕ) (hj : j ≤ N) (h : realFrameSpace) (r v : H.E) :
    let P (k : ℕ) := orderedPower S k h
    ⟪P (j+1), orderedRecover S N (orderedPure r v)⟫_ℂ =
      (((j+1 : ℕ) : ℂ)⁻¹) * (⟪P 1, r⟫_ℂ * ⟪P j, v⟫_ℂ) := by
  dsimp only
  rw [datedFlight_recover_pair S N j hj h, orderedPure_inner]

/-- At count `j+1` the crossed response pairs through creation against
power `j-1` and contraction through the `(1,j)` split. -/
theorem datedFlight_crossing_pair (T : Op H) (N j : ℕ) (hj : j ≤ N)
    (h : realFrameSpace) (r v : H.E) :
    let P (k : ℕ) := orderedPower S k h
    let Λ := orderedOpening S T
    ⟪P (j+1), orderedRecover S N (orderedCrossing S T N (orderedPure r v))⟫_ℂ =
      (((j+1 : ℕ) : ℂ)⁻¹) *
        ((if j = 0 then 0 else 2 * ⟪P 2, T r⟫_ℂ * ⟪P (j-1), v⟫_ℂ) -
          ⟪orderedPure ((orderedInsert r).adjoint (Λ (P 1))) (P j), orderedSplit S 1 j v⟫_ℂ) := by
  intro P Λ
  refine (datedFlight_recover_pair S N j hj h _).trans
    (congrArg (fun z : ℂ => (((j+1 : ℕ) : ℂ)⁻¹) * z) ?_)
  let K := crossingSplit S N
  let I := ContinuousLinearMap.id ℂ H.E
  have hOpening : ⟪P 1, (orderedInsert (P 1)).adjoint (Λ r)⟫_ℂ = 2 * ⟪P 2, T r⟫_ℂ := by
    have hsplit : orderedSplit S 1 1 (P 2) = orderedPure (P 1) (P 1) :=
      orderedSplit_power S 1 1 h
    rw [ContinuousLinearMap.adjoint_inner_right, orderedInsert_apply, ← hsplit]
    change ⟪orderedSplit S 1 1 (P 2), orderedSplit S 1 1 (T r)⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, orderedSplit_adjoint, Nat.choose_one_right,
      inner_smul_right, datedFlight_power_count S 2 h]
    rfl
  have hCreate : ⟪P j, K.adjoint (orderedPure ((orderedInsert (P 1)).adjoint (Λ r)) v)⟫_ℂ =
      if j = 0 then 0 else 2 * ⟪P 2, T r⟫_ℂ * ⟪P (j-1), v⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪crossingSplit S N (P j), _⟫_ℂ = _
    rw [crossingSplit, _root_.sum_apply, sum_inner]
    cases j with
    | zero =>
      rw [ite_eq_left rfl]
      apply sum_eq_zero
      intro k _
      have hz : orderedSplit S 1 k (P 0) = 0 :=
        orderedLower_split_count S k 0 _ (by omega)
      rw [hz, inner_zero_left]
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero j),
        sum_eq_single_of_mem j (mem_range.mpr (by omega))]
      · have hsplit : orderedSplit S 1 j (P (j+1)) = orderedPure (P 1) (P j) := by
          change orderedSplit S 1 j (orderedPower S (j+1) h) = _
          rw [Nat.add_comm j 1, orderedSplit_power]
        rw [hsplit, orderedPure_inner, hOpening, Nat.add_sub_cancel_right]
      · intro k _ hk
        have hz : orderedSplit S 1 k (P (j+1)) = 0 :=
          orderedLower_split_count S k (j+1) _ (by omega)
        rw [hz, inner_zero_left]
  have hContract : ⟪P j, (orderedInsert ((orderedInsert r).adjoint (Λ (P 1)))).adjoint (K v)⟫_ℂ =
      ⟪orderedPure ((orderedInsert r).adjoint (Λ (P 1))) (P j), orderedSplit S 1 j v⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, orderedInsert_apply]
    change ⟪_, crossingSplit S N v⟫_ℂ = _
    rw [crossingSplit, _root_.sum_apply, inner_sum,
      sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    intro k _ hk
    exact datedFlight_split_pair_zero S k j _ h v hk.symm
  rw [← orderedInsert_apply, ← ContinuousLinearMap.adjoint_inner_right]
  change ⟪P j, (orderedInsert (P 1)).adjoint
    (fieldCreate S T N (orderedPure r v) -
      (orderedTensorMap Λ.adjoint I ∘L orderedAssociate ∘L orderedTensorMap I K)
        (orderedPure r v))⟫_ℂ = _
  rw [map_sub, fieldCreate_contract S T N h r v]
  simp only [ContinuousLinearMap.comp_apply, orderedTensorMap_pure]
  change ⟪P j, K.adjoint (orderedPure ((orderedInsert (P 1)).adjoint (Λ r)) v) -
    (orderedInsert (P 1)).adjoint (orderedTensorMap Λ.adjoint (ContinuousLinearMap.id ℂ H.E)
      (orderedAssociate (orderedPure r (K v))))⟫_ℂ = _
  rw [crossing_contract, inner_sub_right, hCreate, hContract]

end QG.Scalar.Scattering
