import QG.Scalar.Scattering.Products.OrderedLower
import QG.Scalar.Scattering.Products.OrderedFinite

/-! Recovery of low-occupation vectors from their one-leg contractions. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} (S : Sectors H)

/-- Recombine the one-leg splits with the inverse occupation factors. -/
def orderedRecover (N : ℕ) : OrderedTensor H.E H.E →L[ℂ] H.E :=
  ∑ k ∈ Finset.range (N+1), (((k+1 : ℕ) : ℂ)⁻¹) • (orderedSplit S 1 k).adjoint

private theorem orderedLower_output_count {N k : ℕ} (hk : k ≤ N) (u : realFrameSpace)
    {v : H.E} (hv : v ∈ orderedLow S N) :
    orderedCount S k (orderedLower S N u v) = orderedLower S N u (orderedCount S (k+1) v) := by
  apply orderedLow_ext S ((orderedCount S k).comp (orderedLower S N u))
    ((orderedLower S N u).comp (orderedCount S (k+1))) _ hv
  intro n hn x
  change orderedCount S k (orderedLower S N u (orderedPower S n x)) =
    orderedLower S N u (orderedCount S (k+1) (orderedPower S n x))
  cases n with
  | zero =>
    have hCount : orderedCount S (k+1) (orderedPower S 0 x) = 0 := by
      change orderedCount S (k+1) (orderedCount S 0 (S.expVec (configuration x))) = 0
      rw [orderedCount_count, ite_eq_right (by omega : k+1 ≠ 0)]
    rw [hCount, orderedPower_zero, orderedLower_vac, map_zero, map_zero]
  | succ j =>
    rw [orderedLower_power S (Nat.le_of_succ_le hn), map_smul]
    change (⟪u, x⟫_ℝ : ℂ) • orderedCount S k (orderedCount S j (S.expVec (configuration x))) =
      orderedLower S N u (orderedCount S (k+1) (orderedCount S (j+1) (S.expVec (configuration x))))
    rw [orderedCount_count, orderedCount_count]
    by_cases he : k = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact (orderedLower_power S hk u x).symm
    · rw [ite_eq_right he, ite_eq_right (by omega : k+1 ≠ j+1), smul_zero, map_zero]

/-- A vacuum-orthogonal low-occupation vector is determined by its one-leg
contractions, with `orderedRecover` giving the reconstruction. -/
theorem orderedRecover_eq {N : ℕ} {v : H.E} (hv : v ∈ orderedLow S N)
    (ho : ⟪S.vac, v⟫_ℂ = 0) (t : OrderedTensor H.E H.E)
    (h : ∀ u : realFrameSpace, orderedLower S N u v = (orderedInsert (orderedPower S 1 u)).adjoint t) :
    orderedRecover S N t = v := by
  have hTerm (k : ℕ) (hk : k ≤ N) :
      (orderedSplit S 1 k).adjoint t = ((k+1 : ℕ) : ℂ) • orderedCount S (k+1) v := by
    let A := orderedSplit S 1 k
    have hAdj : A.adjoint t = A.adjoint (A v) := by
      apply eqByTotal (config_total S)
      intro u
      let E := S.expVec (configuration u)
      let e := orderedPower S k u
      let I : H.E →L[ℂ] OrderedTensor H.E H.E := orderedInsert (orderedPower S 1 u)
      have hSplit : A E = I e := orderedSplit_exp S 1 k u
      change ⟪E, A.adjoint t⟫_ℂ = ⟪E, A.adjoint (A v)⟫_ℂ
      calc
        _ = ⟪e, orderedLower S N u v⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_right, hSplit, h u,
            ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪e, orderedCount S k (orderedLower S N u v)⟫_ℂ := by
          rw [← orderedCount_adjoint S k, ContinuousLinearMap.adjoint_inner_right, orderedCount_power]
        _ = ⟪e, orderedLower S N u (orderedCount S (k+1) v)⟫_ℂ := by
          rw [orderedLower_output_count S hk u hv]
        _ = _ := by
          rw [orderedLower_count S hk, ContinuousLinearMap.adjoint_inner_right,
            ContinuousLinearMap.adjoint_inner_right, hSplit]
    rw [hAdj]
    change (orderedSplit S 1 k).adjoint (orderedSplit S 1 k v) = _
    rw [orderedSplit_adjoint, Nat.choose_one_right, Nat.add_comm 1 k]
  have hZero : orderedCount S 0 v = 0 := by
    apply eqByTotal (config_total S)
    intro u
    rw [inner_zero_right, ← orderedCount_adjoint S 0, ContinuousLinearMap.adjoint_inner_right]
    change ⟪orderedPower S 0 u, v⟫_ℂ = 0
    rwa [orderedPower_zero]
  have hSum := orderedLow_sum S (orderedLow_mono S (Nat.le_succ N) hv)
  rw [Finset.sum_range_succ', hZero, add_zero] at hSum
  rw [orderedRecover, sum_apply, ← hSum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [smul_apply, hTerm k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), one_smul]

end QG.Scalar.Scattering
