import QG.Scalar.Scattering.Products.OrderedLine
import QG.Scalar.Scattering.Products.OrderedLower

/-! The ordered line in a real configuration direction on finite occupations. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition InnerProductSpace

open private config_total from QG.Boson.Removal.Extension

private theorem orderedConfig_one_inner {H : Hilbert} (S : Sectors H) (u v : realFrameSpace) :
    ⟪orderedPower S 1 u, orderedPower S 1 v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using orderedPower_inner S 1 u v

private theorem orderedConfig_exp_power {H : Hilbert} (S : Sectors H)
    (k : ℕ) (u v : realFrameSpace) :
    ⟪S.expVec (configuration u), orderedPower S k v⟫_ℂ =
      ⟪orderedPower S k u, orderedPower S k v⟫_ℂ :=
  (orderedPower_exp S k u v).trans (orderedPower_inner S k u v).symm

private theorem orderedConfig_adjoint_pair {H : Hilbert} (S : Sectors H)
    {N k : ℕ} (hk : k ≤ N) (r u w : realFrameSpace) :
    ⟪S.expVec (configuration u), (orderedLower S N r).adjoint (orderedPower S k w)⟫_ℂ =
      (⟪u, r⟫_ℝ : ℂ) * ⟪orderedPower S k u, orderedPower S k w⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_right, orderedLower, sum_apply, sum_inner,
    Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
  · rw [ContinuousLinearMap.comp_apply, orderedSplit_exp, orderedInsert_adjoint, inner_smul_left,
      inner_conj_symm, orderedConfig_one_inner]
  · intro j _ hj
    rw [ContinuousLinearMap.comp_apply, orderedSplit_exp, orderedInsert_adjoint, inner_smul_left,
      orderedPower_orthogonal S hj, mul_zero]

private theorem orderedConfig_lift_pair {H : Hilbert} (S : Sectors H)
    (r s : ℕ) (M : Op H) (k : ℕ) (u v : realFrameSpace) :
    ⟪S.expVec (configuration u), orderedLift S r s M k (S.expVec (configuration v))⟫_ℂ =
      if s ≤ k then ⟪orderedPower S r u, M (orderedPower S s v)⟫_ℂ *
        ⟪orderedPower S (k-s) u, orderedPower S (k-s) v⟫_ℂ else 0 := by
  by_cases h : s ≤ k
  · rw [orderedLift, ite_eq_left h, ite_eq_left h, orderedBlock_pair]
  · rw [orderedLift, ite_eq_right h, ite_eq_right h, zero_apply, inner_zero_right]

variable {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H) (T : Op x.H)

private theorem orderedConfig_column_pair (hF : x.F = S.fock c.hbar)
    (k : ℕ) (r u w : realFrameSpace) :
    ⟪S.expVec (configuration u),
        orderedLine p S T (configuration r) k (S.expVec (configuration w))⟫_ℂ =
      (⟪u, r⟫_ℝ : ℂ) * ⟪orderedPower S k u, orderedPower S k w⟫_ℂ -
        (if 1 ≤ k then (⟪r, w⟫_ℝ : ℂ) *
          ⟪orderedPower S (k-1) u, orderedPower S (k-1) w⟫_ℂ else 0) := by
  have hShift : orderedShift S (configuration r) = 0 := by
    unfold orderedShift
    rw [shift_config]
    simpa only [zero_smul, Complex.ofReal_zero, pow_one] using orderedPower_smul S 1 0 r
  have hCross (z : x.H.E) :
      (orderedOpening S T).adjoint (orderedInsert (0 : x.H.E) z) = 0 := by
    rw [orderedInsert_apply]
    have hPure : orderedPure (0 : x.H.E) z = 0 := by
      apply norm_eq_zero.mp
      rw [orderedPure_norm, norm_zero, zero_mul]
    rw [hPure, map_zero]
  simp only [orderedLine, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, add_apply, sub_apply, smul_apply,
    inner_add_right, inner_sub_right, inner_smul_right, orderedConfig_lift_pair, Nat.zero_le,
    ite_true, Nat.sub_zero, inner_right_rankOne_apply, orderedPower_zero, S.vac_unit, mul_one,
    one_mul, ContinuousLinearMap.comp_apply, hShift, hCross, map_zero, zero_apply,
    inner_zero_right, zero_mul, mul_zero, ite_self, add_zero, sub_zero,
    ← orderedPower_single p S hF r, orderedConfig_one_inner]

/-- On a finite occupation interval the real configuration line is
creation minus annihilation, with the outgoing term retained at the top. -/
theorem orderedLine_config (hF : x.F = S.fock c.hbar) {A : Shear c}
    (hT : OrderedVertex S A T) (r : realFrameSpace) {N : ℕ} {v : x.H.E}
    (hv : v ∈ orderedLow S N) :
    orderedAct (orderedLine p S T (configuration r)) N v =
      (orderedLower S N r).adjoint v - orderedLower S N r v := by
  have hLine := orderedLine_expansion p S T hF hT (config_valid r)
  change _ = ((orderedLower S N r).adjoint - orderedLower S N r) v
  apply orderedLow_ext S _ _ _ hv
  intro k hk w
  rw [hLine.act_power hk]
  apply eqByTotal (config_total S)
  intro u
  rw [orderedConfig_column_pair p S T hF, sub_apply, inner_sub_right,
    orderedConfig_adjoint_pair S hk]
  congr 1
  cases k with
  | zero =>
    simp only [orderedPower_zero, orderedLower_vac, inner_zero_right,
      ite_eq_right (by decide : ¬ 1 ≤ 0)]
  | succ k =>
    rw [orderedLower_power S (Nat.le_of_succ_le hk), inner_smul_right, orderedConfig_exp_power,
      ite_eq_left (Nat.succ_le_succ (Nat.zero_le _)), Nat.succ_sub_one]

end QG.Scalar.Scattering
