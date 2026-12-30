import QG.Scalar.Scattering.Products.OrderedSplit
import QG.Scalar.Scattering.Products.OrderedFinite

/-! The finite Fock product obtained from the adjoints of the ordered number splits. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} (S : Sectors H)

/-- Join two ordered tensor factors by summing the splits through the indicated counts. -/
def fieldJoin (r s : ℕ) : OrderedTensor H.E H.E →L[ℂ] H.E :=
  ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (s+1), (orderedSplit S i j).adjoint

private theorem fieldJoin_sum_power_pair {r : ℕ} {a : H.E} (ha : a ∈ orderedLow S r)
    (h : realFrameSpace) :
    (∑ i ∈ Finset.range (r+1), ⟪orderedPower S i h, a⟫_ℂ) =
      ⟪S.expVec (configuration h), a⟫_ℂ := by
  simp only [orderedPower, ← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint,
    ← inner_sum, orderedLow_sum S ha]

/-- Coherent pairing turns the finite Fock product into scalar multiplication. -/
theorem fieldJoin_pair {r s : ℕ} {a b : H.E} (ha : a ∈ orderedLow S r)
    (hb : b ∈ orderedLow S s) (h : realFrameSpace) :
    ⟪S.expVec (configuration h), fieldJoin S r s (orderedPure a b)⟫_ℂ =
      ⟪S.expVec (configuration h), a⟫_ℂ * ⟪S.expVec (configuration h), b⟫_ℂ := by
  simp only [fieldJoin, sum_apply, inner_sum, ContinuousLinearMap.adjoint_inner_right,
    orderedSplit_exp, orderedPure_inner, ← Finset.mul_sum, ← Finset.sum_mul,
    fieldJoin_sum_power_pair S ha, fieldJoin_sum_power_pair S hb]

private theorem orderedSplit_adjoint_count (i j : ℕ) (v : OrderedTensor H.E H.E) :
    orderedCount S (i+j) ((orderedSplit S i j).adjoint v) = (orderedSplit S i j).adjoint v := by
  have hSplit : (orderedSplit S i j).comp (orderedCount S (i+j)) = orderedSplit S i j :=
    ContinuousLinearMap.ext (orderedSplit_count S i j)
  have hAdj := congrArg (fun T : H.E →L[ℂ] OrderedTensor H.E H.E => T.adjoint) hSplit
  change ((orderedSplit S i j).comp (orderedCount S (i+j))).adjoint =
    (orderedSplit S i j).adjoint at hAdj
  rw [ContinuousLinearMap.adjoint_comp, orderedCount_adjoint] at hAdj
  exact DFunLike.congr_fun hAdj v

/-- All inputs to the join, including non-elementary tensors, land through count r+s. -/
theorem fieldJoin_low (r s : ℕ) (v : OrderedTensor H.E H.E) :
    fieldJoin S r s v ∈ orderedLow S (r+s) := by
  simp only [fieldJoin, sum_apply]
  refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun j hj => ?_
  have hir := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hjs := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact orderedLow_of_count S (Nat.add_le_add hir hjs) (orderedSplit_adjoint_count S i j v)

/-- Enlarging or changing the cutoff bounds leaves the product of a compatible pair unchanged. -/
theorem fieldJoin_eq_of_low {r s r' s' : ℕ} {a b : H.E}
    (ha : a ∈ orderedLow S r) (hb : b ∈ orderedLow S s)
    (ha' : a ∈ orderedLow S r') (hb' : b ∈ orderedLow S s') :
    fieldJoin S r s (orderedPure a b) = fieldJoin S r' s' (orderedPure a b) := by
  apply eqByTotal (config_total S)
  intro h
  rw [fieldJoin_pair S ha hb, fieldJoin_pair S ha' hb']

theorem fieldJoin_assoc {r s n : ℕ} {a b d : H.E}
    (ha : a ∈ orderedLow S r) (hb : b ∈ orderedLow S s) (hd : d ∈ orderedLow S n) :
    fieldJoin S (r+s) n (orderedPure (fieldJoin S r s (orderedPure a b)) d) =
      fieldJoin S r (s+n) (orderedPure a (fieldJoin S s n (orderedPure b d))) := by
  apply eqByTotal (config_total S)
  intro h
  rw [fieldJoin_pair S (fieldJoin_low S r s _) hd, fieldJoin_pair S ha (fieldJoin_low S s n _),
    fieldJoin_pair S ha hb, fieldJoin_pair S hb hd, mul_assoc]

theorem fieldJoin_comm {r s : ℕ} {a b : H.E} (ha : a ∈ orderedLow S r)
    (hb : b ∈ orderedLow S s) :
    fieldJoin S r s (orderedPure a b) = fieldJoin S s r (orderedPure b a) := by
  apply eqByTotal (config_total S)
  intro h
  rw [fieldJoin_pair S ha hb, fieldJoin_pair S hb ha, mul_comm]

private theorem fieldJoin_vac_pair (h : realFrameSpace) :
    ⟪S.expVec (configuration h), S.vac⟫_ℂ = 1 := by
  rw [← fieldJoin_sum_power_pair S (orderedLow_vac S) h]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, orderedPower_zero, S.vac_unit]

theorem fieldJoin_vac_left {r : ℕ} {a : H.E} (ha : a ∈ orderedLow S r) :
    fieldJoin S 0 r (orderedPure S.vac a) = a := by
  apply eqByTotal (config_total S)
  intro h
  rw [fieldJoin_pair S (orderedLow_vac S) ha, fieldJoin_vac_pair S h, one_mul]

theorem fieldJoin_vac_right {r : ℕ} {a : H.E} (ha : a ∈ orderedLow S r) :
    fieldJoin S r 0 (orderedPure a S.vac) = a :=
  (fieldJoin_comm S ha (orderedLow_vac S)).trans (fieldJoin_vac_left S ha)

end QG.Scalar.Scattering
