import QG.Scalar.Integration.Splitting.RegisteredGroups
import QG.Scalar.Scattering.Clustering.FieldSplitPair

/-! The signed free limits remove the all-singleton component from the
group action on split field families. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Recognition Scattering Canonical.CellFrame

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {out : Bool} {U : Unitary x.H x.H}

private theorem split_free_pair {f : ℝ → x.H.E} (hf : f ∈ fieldFamilies x) (v : x.H.E) :
    Tendsto (fun t => ⟪x.F.free t v, f t⟫_ℂ) (times out) (𝓝 0) := by
  refine (SplitOutput.weak (fieldFamilies_split hf) out v).congr fun t => ?_
  have hStar : star (forward c.hbar t) = forward c.hbar (-t) := by
    simp only [forwardWave, ← waveNeg, neg_div, neg_neg]
  rw [Fock.free, Fock.free, ← hStar, ← boundedAdj _ (forwardBB c.hbar t),
    ContinuousLinearMap.adjoint_inner_right]

private theorem fieldAction_of_group {T : Op x.H}
    (h : FieldAction out (fieldFamilies x) (groupFamilies x) T)
    (hi : ∀ v, ∃ w, Tendsto (fun t => T.adjoint (x.F.free t v) - x.F.free t w)
      (times out) (𝓝 0)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) T := by
  intro u hu ε hε
  obtain ⟨g, hg, hApprox⟩ := h u hu (ε / 2) (half_pos hε)
  obtain ⟨f, hf, v, rfl⟩ := groupFamilies_mem.mp hg
  obtain ⟨C, hC⟩ := fieldFamilies_bounded hu
  obtain ⟨w, hFree⟩ := hi v
  have hPerturb : Tendsto
      (fun t => ⟪T.adjoint (x.F.free t v) - x.F.free t w, u t⟫_ℂ) (times out) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun t => ‖T.adjoint (x.F.free t v) - x.F.free t w‖ * C)
    · intro t
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _))
    · simpa only [norm_zero, zero_mul] using hFree.norm.mul_const C
  have hAction : Tendsto (fun t => ⟪x.F.free t v, T (u t)⟫_ℂ) (times out) (𝓝 0) := by
    have hLimit := hPerturb.add (split_free_pair (out := out) hu w)
    rw [zero_add] at hLimit
    refine hLimit.congr fun t => ?_
    rw [inner_sub_left, sub_add_cancel, ContinuousLinearMap.adjoint_inner_left]
  let err (t : ℝ) := T (u t) - (f t + x.F.free t v)
  have hPair : Tendsto (fun t => ⟪x.F.free t v, err t⟫_ℂ) (times out) (𝓝 (-⟪v, v⟫_ℂ)) := by
    have hLimit := (hAction.sub (split_free_pair (out := out) hf v)).sub
      (tendsto_const_nhds (x := ⟪v, v⟫_ℂ))
    rw [sub_zero, zero_sub] at hLimit
    refine hLimit.congr fun t => ?_
    have hSelf : ⟪x.F.free t v, x.F.free t v⟫_ℂ = ⟪v, v⟫_ℂ := by
      simp only [inner_self_eq_norm_sq_to_K, free_norm]
    simp only [err, inner_sub_right, inner_add_right, hSelf, sub_sub]
  have hV : ‖v‖ ≤ ε / 2 := by
    have : (times out).NeBot := by
      cases out
      · exact inferInstanceAs (atBot : Filter ℝ).NeBot
      · exact inferInstanceAs (atTop : Filter ℝ).NeBot
    have hSq : ‖v‖ * ‖v‖ ≤ (ε / 2) * ‖v‖ := by
      have hBound : ∀ᶠ t in times out, ‖⟪x.F.free t v, err t⟫_ℂ‖ ≤ (ε / 2) * ‖v‖ := by
        filter_upwards [hApprox] with t ht
        rw [mul_comm (ε / 2)]
        exact (norm_inner_le_norm _ _).trans (by
          rw [free_norm]
          exact mul_le_mul_of_nonneg_left ht (norm_nonneg _))
      simpa only [norm_neg, inner_self_eq_norm_sq_to_K, pow_two, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg v)] using le_of_tendsto hPair.norm hBound
    rcases eq_or_lt_of_le (norm_nonneg v) with hz | hp
    · rw [← hz]
      exact (half_pos hε).le
    · exact le_of_mul_le_mul_right hSq hp
  refine ⟨f, hf, ?_⟩
  filter_upwards [hApprox] with t ht
  change ‖T (u t) - f t‖ ≤ ε
  calc
    ‖T (u t) - f t‖ = ‖err t + x.F.free t v‖ := by
      unfold err
      congr 1
      abel
    _ ≤ ‖err t‖ + ‖x.F.free t v‖ := norm_add_le _ _
    _ ≤ ε := by
      rw [free_norm]
      exact (add_le_add ht hV).trans_eq (add_halves ε)

/-- A self-adjoint generator killing free orbits has no outgoing
free component on a split family. This applies before exponentiation. -/
theorem group_decay_field {T : Op x.H}
    (h : FieldAction out (fieldFamilies x) (groupFamilies x) T)
    (hs : IsSelfAdjoint T) (hf : decaysOnFree x T) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) T := by
  refine fieldAction_of_group h fun v => ⟨0, ?_⟩
  simp only [hs.adjoint_eq, map_zero, sub_zero]
  exact hf out v

private theorem unitary_field
    (h : FieldAction out (groupFamilies x) (groupFamilies x) (unitaryOp U))
    (hi : decaysOnFree x (unitaryOp U.symm - 1)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp U) := by
  refine fieldAction_of_group (fun u hu => h u (groupFamilies_field x hu)) fun v => ⟨v, ?_⟩
  have hAdj : (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
  rw [hAdj]
  exact hi out v

/-- Both signed free decays force the group actions on split families
to remain in the asymptotic closure of split families. -/
theorem GroupPair.fieldPair (h : GroupPair x out U)
    (hf : decaysOnFree x (unitaryOp U - 1))
    (hi : decaysOnFree x (unitaryOp U.symm - 1)) :
    FieldPair x out U :=
  ⟨unitary_field h.1 hi,
    unitary_field h.2 (by simpa only [LinearIsometryEquiv.symm_symm] using hf)⟩

end QG.Scalar.Integration.RegisteredSplitting
