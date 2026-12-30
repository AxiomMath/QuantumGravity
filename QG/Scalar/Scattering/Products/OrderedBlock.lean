import QG.Scalar.Scattering.Products.OrderedSplit

/-! Ordered blocks with a bounded active operator and a shared spectator factor. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

variable {H : Hilbert} (S : Sectors H)

/-- Lift the active operator to a block with exactly `k` common legs. -/
def orderedBlock (r s : ℕ) (M : Op H) (k : ℕ) : Op H :=
  (orderedSplit S r k).adjoint.comp
    ((orderedTensorMap M (ContinuousLinearMap.id ℂ H.E)).comp (orderedSplit S s k))

theorem orderedBlock_input (r s : ℕ) (M : Op H) (k : ℕ) (v : H.E) :
    orderedBlock S r s M k (orderedCount S (s+k) v) = orderedBlock S r s M k v := by
  simp only [orderedBlock, ContinuousLinearMap.comp_apply, orderedSplit_count]

theorem orderedBlock_output (r s : ℕ) (M : Op H) (k : ℕ) (v : H.E) :
    orderedCount S (r+k) (orderedBlock S r s M k v) = orderedBlock S r s M k v := by
  have hSplit : (orderedSplit S r k).comp (orderedCount S (r+k)) = orderedSplit S r k :=
    ContinuousLinearMap.ext (orderedSplit_count S r k)
  have hAdj := congrArg (fun T : H.E →L[ℂ] OrderedTensor H.E H.E => T.adjoint) hSplit
  change ((orderedSplit S r k).comp (orderedCount S (r+k))).adjoint =
    (orderedSplit S r k).adjoint at hAdj
  rw [ContinuousLinearMap.adjoint_comp, orderedCount_adjoint] at hAdj
  exact DFunLike.congr_fun hAdj
    (orderedTensorMap M (ContinuousLinearMap.id ℂ H.E) (orderedSplit S s k v))

theorem orderedBlock_pair (r s : ℕ) (M : Op H) (k : ℕ) (u v : realFrameSpace) :
    ⟪S.expVec (configuration u), orderedBlock S r s M k (S.expVec (configuration v))⟫_ℂ =
      ⟪orderedPower S r u, M (orderedPower S s v)⟫_ℂ *
        ⟪orderedPower S k u, orderedPower S k v⟫_ℂ := by
  simp only [orderedBlock, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    orderedSplit_exp, orderedTensorMap_pure, ContinuousLinearMap.id_apply, orderedPure_inner]

theorem orderedBlock_bound (r s : ℕ) (M : Op H) (k : ℕ) (v : realFrameSpace) :
    ‖orderedBlock S r s M k (S.expVec (configuration v))‖ ≤
      ‖M (orderedPower S s v)‖ * (Real.sqrt ((r+k).choose r) * ‖orderedPower S k v‖) := by
  simp only [orderedBlock, ContinuousLinearMap.comp_apply, orderedSplit_exp, orderedTensorMap_pure,
    ContinuousLinearMap.id_apply]
  calc
    _ ≤ ‖(orderedSplit S r k).adjoint‖ *
        ‖orderedPure (M (orderedPower S s v)) (orderedPower S k v)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.sqrt ((r+k).choose r) * (‖M (orderedPower S s v)‖ * ‖orderedPower S k v‖) := by
      rw [LinearIsometryEquiv.norm_map, orderedPure_norm]
      exact mul_le_mul_of_nonneg_right (orderedSplit_norm_le S r k) (by positivity)
    _ = _ := mul_left_comm _ _ _

theorem orderedBlock_smul (r s : ℕ) (M : Op H) (k : ℕ) (t : ℝ) (v : realFrameSpace) :
    orderedBlock S r s M k (S.expVec (configuration (t • v))) =
      (t : ℂ) ^ (s+k) • orderedBlock S r s M k (S.expVec (configuration v)) := by
  calc
    _ = orderedBlock S r s M k (orderedPower S (s+k) (t • v)) :=
      (orderedBlock_input S r s M k _).symm
    _ = _ := by rw [orderedPower_smul, map_smul, orderedPower, orderedBlock_input]

end QG.Scalar.Scattering
