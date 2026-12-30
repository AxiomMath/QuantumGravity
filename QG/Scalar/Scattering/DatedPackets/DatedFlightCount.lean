import QG.Scalar.Scattering.Products.OrderedFree
import QG.Scalar.Scattering.Products.FieldCreate

/-! Occupation projections of the recovered free and crossed tensor terms. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

open private recover_power_pair from QG.Scalar.Scattering.Products.OrderedFree
open private crossingSplit crossing_contract from QG.Scalar.Scattering.Products.OrderedCrossing
open private fieldCreate_contract from QG.Scalar.Scattering.Products.FieldCreate
open private orderedLower_split_count from QG.Scalar.Scattering.Products.OrderedLower
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} (S : Sectors H)

private theorem datedFlight_count_ext {j : ℕ} {u v : H.E}
    (h : ∀ a, ⟪orderedPower S j a, u⟫_ℂ = ⟪orderedPower S j a, v⟫_ℂ) :
    orderedCount S j u = orderedCount S j v := by
  let w := orderedCount S j (u - v)
  let L := innerSL ℂ w
  have hspan : Submodule.span ℂ (Set.range (orderedPower S j)) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change ⟪orderedCount S j (u - v), orderedPower S j a⟫_ℂ = 0
    rw [inner_eq_zero_symm, ← ContinuousLinearMap.adjoint_inner_left, orderedCount_adjoint,
      orderedCount_power, inner_sub_right, h, sub_self]
  have hw : w ∈ L.ker :=
    closure_minimal hspan L.isClosed_ker (orderedPower_span S j (u - v))
  change ⟪w, w⟫_ℂ = 0 at hw
  exact sub_eq_zero.mp (by simpa only [w, map_sub] using (inner_self_eq_zero (𝕜 := ℂ)).mp hw)

private theorem datedFlight_power_count (j : ℕ) (a : realFrameSpace) (v : H.E) :
    ⟪orderedPower S j a, orderedCount S j v⟫_ℂ = ⟪orderedPower S j a, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, orderedCount_adjoint, orderedCount_power]

/-- Every recovered tensor has zero vacuum projection. -/
theorem datedFlight_count_zero (N : ℕ) (z : OrderedTensor H.E H.E) :
    orderedCount S 0 (orderedRecover S N z) = 0 := by
  rw [← map_zero (orderedCount S 0)]
  apply datedFlight_count_ext
  intro a
  rw [recover_power_pair, inner_zero_right]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega : 0 ≠ j+1)

/-- The recovered pure tensor at count `j+1` uses only count `j` of its
second factor. -/
theorem datedFlight_count_pure (N j : ℕ) (u v : H.E) :
    orderedCount S (j+1) (orderedRecover S N (orderedPure u v)) =
      orderedCount S (j+1) (orderedRecover S N (orderedPure u (orderedCount S j v))) := by
  apply datedFlight_count_ext
  intro a
  rw [recover_power_pair, recover_power_pair]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : j+1 = k+1
  · have he : k = j := by omega
    subst k
    simp only [orderedPure_inner, datedFlight_power_count]
  · simp only [ite_eq_right hk]

private theorem datedFlight_split_pair_zero (k m : ℕ) (a : H.E) (h : realFrameSpace)
    (v : H.E) (hne : m ≠ k) :
    ⟪orderedPure a (orderedPower S m h), orderedSplit S 1 k v⟫_ℂ = 0 := by
  let L := (innerSL ℂ (orderedPure a (orderedPower S m h))).comp (orderedSplit S 1 k)
  have hL : L = 0 := by
    apply onTotal (config_total S)
    intro b
    simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, orderedSplit_exp,
      orderedPure_inner, orderedPower_orthogonal S hne, mul_zero, zero_apply]
  exact DFunLike.congr_fun hL v

private theorem datedFlight_crossing_pair (T : Op H) (N m : ℕ) (h : realFrameSpace)
    (u v : H.E) (hminus : orderedCount S (m+1) v = 0)
    (hplus : ∀ k, k+1 = m → orderedCount S k v = 0) :
    ⟪orderedPure (orderedPower S 1 h) (orderedPower S m h),
      orderedCrossing S T N (orderedPure u v)⟫_ℂ = 0 := by
  let a := orderedPower S 1 h
  let b := orderedPower S m h
  let Λ := orderedOpening S T
  let K := crossingSplit S N
  let I := ContinuousLinearMap.id ℂ H.E
  have hCreate : ⟪b, K.adjoint (orderedPure ((orderedInsert a).adjoint (Λ u)) v)⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪crossingSplit S N (orderedPower S m h), _⟫_ℂ = 0
    rw [crossingSplit, sum_apply, sum_inner]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : 1+k = m
    · rw [← hk, orderedSplit_power, orderedPure_inner, ← datedFlight_power_count S k h v,
        hplus k (by omega), inner_zero_right, mul_zero]
    · have hz : orderedSplit S 1 k (orderedPower S m h) = 0 :=
        orderedLower_split_count S k m _ hk
      rw [hz, inner_zero_left]
  have hContract : ⟪b, (orderedInsert ((orderedInsert u).adjoint (Λ a))).adjoint (K v)⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right, orderedInsert_apply]
    change ⟪_, crossingSplit S N v⟫_ℂ = 0
    rw [crossingSplit, sum_apply, inner_sum]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : m = k
    · subst k
      rw [← orderedSplit_count S 1 m v, Nat.add_comm 1 m, hminus, map_zero, inner_zero_right]
    · exact datedFlight_split_pair_zero S k m _ h v hk
  rw [← orderedInsert_apply, ← ContinuousLinearMap.adjoint_inner_right]
  change ⟪b, (orderedInsert a).adjoint
    (fieldCreate S T N (orderedPure u v) -
      (orderedTensorMap Λ.adjoint I ∘L orderedAssociate ∘L orderedTensorMap I K)
        (orderedPure u v))⟫_ℂ = 0
  rw [map_sub, fieldCreate_contract S T N h u v]
  simp only [ContinuousLinearMap.comp_apply, orderedTensorMap_pure]
  change ⟪b, K.adjoint (orderedPure ((orderedInsert a).adjoint (Λ u)) v) -
    (orderedInsert a).adjoint (orderedTensorMap Λ.adjoint (ContinuousLinearMap.id ℂ H.E)
      (orderedAssociate (orderedPure u (K v))))⟫_ℂ = 0
  rw [crossing_contract, inner_sub_right, hCreate, hContract, sub_self]

/-- A crossed tensor can contribute at count `j` after recovery only from
counts `j` and `j-2` of the second input, with the latter requiring `2 ≤ j`. -/
theorem datedFlight_count_crossing (T : Op H) (N j : ℕ) (u v : H.E)
    (hj : orderedCount S j v = 0) (hprev : 2 ≤ j → orderedCount S (j-2) v = 0) :
    orderedCount S j (orderedRecover S N (orderedCrossing S T N (orderedPure u v))) = 0 := by
  rw [← map_zero (orderedCount S j)]
  apply datedFlight_count_ext
  intro h
  rw [recover_power_pair, inner_zero_right]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : j = m+1
  · rw [ite_eq_left hm]
    have hplus (k : ℕ) (hk : k+1 = m) : orderedCount S k v = 0 := by
      rw [show k = j-2 by omega]
      exact hprev (by omega)
    rw [datedFlight_crossing_pair S T N m h u v (by simpa only [hm] using hj) hplus, mul_zero]
  · rw [ite_eq_right hm]

end QG.Scalar.Scattering
