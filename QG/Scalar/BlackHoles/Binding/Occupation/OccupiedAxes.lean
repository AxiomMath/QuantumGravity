import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Fixed points and the two-axis budget for the installed release adjoints. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory QG.ScalarModel QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Binding.OccupiedAxes

open MovingReleaseFibre (extension extension_onPair extension_orthogonal)

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  {H U K D L U' K' : Hilbert}
  (J : Split H U K) (S : Split D H L) (read : U.E →ₗᵢ[ℂ] Lp D.E 2 μ)

/-- The release adjoint transports the fixed right residual leg to the
fixed left leg of the internal split. -/
theorem adjoint_fixed (P : Op H) (hP : IsSelfAdjoint P) (w : Lp L.E 2 μ)
    (hw : (S.right.pull P).compLpL 2 μ w = w) :
    J.left.pull P ((extension J S read).toContinuousLinearMap.adjoint w) =
      (extension J S read).toContinuousLinearMap.adjoint w := by
  let V := (extension J S read).toContinuousLinearMap
  let A := J.left.pull P
  let B := S.right.pull P
  have hA : A.adjoint = A := by
    change (J.left.pull P).adjoint = J.left.pull P
    rw [← QG.Witness.pullAdjoint J.left.toOperation, hP.adjoint_eq]
  have hB : B.adjoint = B := by
    change (S.right.pull P).adjoint = S.right.pull P
    rw [← QG.Witness.pullAdjoint S.right.toOperation, hP.adjoint_eq]
  have hfix : ∀ᵐ e ∂μ, B (w e) = w e := by
    have h := B.coeFn_compLpL w
    change B.compLpL 2 μ w = w at hw
    rw [hw] at h
    exact h.symm
  apply eqByTotal (QG.Witness.pairTotal J)
  rintro ⟨t, u⟩
  change ⟪J.pair t u, A (V.adjoint w)⟫_ℂ = ⟪J.pair t u, V.adjoint w⟫_ℂ
  conv_lhs => rw [← hA, A.adjoint_inner_right]
  rw [V.adjoint_inner_right, V.adjoint_inner_right]
  change ⟪V (J.left.pull P (J.pair t u)), w⟫_ℂ = ⟪V (J.pair t u), w⟫_ℂ
  rw [J.first, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [extension_onPair J S read (P t) u, extension_onPair J S read t u, hfix]
    with e h₁ h₂ he
  change ⟪extension J S read (J.pair (P t) u) e, w e⟫_ℂ =
    ⟪extension J S read (J.pair t u) e, w e⟫_ℂ
  rw [h₁, h₂, ← S.second P (read u e) t]
  change ⟪B (S.pair (read u e) t), w e⟫_ℂ = ⟪S.pair (read u e) t, w e⟫_ℂ
  rw [← B.adjoint_inner_right, hB, he]

variable (J' : Split H U' K') (read' : U'.E →ₗᵢ[ℂ] Lp D.E 2 μ)

private theorem adjoint_sq_le (apart : ∀ u u', ⟪read u, read' u'⟫_ℂ = 0) (w : Lp L.E 2 μ) :
    ‖(extension J S read).toContinuousLinearMap.adjoint w‖ ^ 2 +
      ‖(extension J' S read').toContinuousLinearMap.adjoint w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  let T := extension J S read
  let T' := extension J' S read'
  let V := T.toContinuousLinearMap
  let V' := T'.toContinuousLinearMap
  let p := T (V.adjoint w)
  let q := T' (V'.adjoint w)
  have hp : ⟪p, w⟫_ℂ = ⟪p, p⟫_ℂ :=
    (V.adjoint_inner_right _ _).symm.trans (T.inner_map_map _ _).symm
  have hq : ⟪q, w⟫_ℂ = ⟪q, q⟫_ℂ :=
    (V'.adjoint_inner_right _ _).symm.trans (T'.inner_map_map _ _).symm
  have hpq : ⟪p, q⟫_ℂ = 0 := extension_orthogonal J J' S read read' apart _ _
  have hqp : ⟪q, p⟫_ℂ = 0 := by rw [← inner_conj_symm, hpq, map_zero]
  have hz : ⟪p + q, w - (p + q)⟫_ℂ = 0 := by
    simp only [inner_sub_right, inner_add_left, inner_add_right, hp, hq, hpq, hqp,
      add_zero, zero_add, sub_self]
  have hsum : (p + q) + (w - (p + q)) = w := by abel
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz
  rw [hsum, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hpq] at hnorm
  change ‖V.adjoint w‖ ^ 2 + ‖V'.adjoint w‖ ^ 2 ≤ ‖w‖ ^ 2
  have hpNorm : ‖p‖ = ‖V.adjoint w‖ := T.norm_map _
  have hqNorm : ‖q‖ = ‖V'.adjoint w‖ := T'.norm_map _
  rw [hpNorm, hqNorm] at hnorm
  linarith [sq_nonneg ‖w - (p + q)‖]

private theorem lp_norm_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ν : Measure X} (u : Lp E 2 ν) :
    ‖u‖ ^ 2 = ∫ e, ‖u e‖ ^ 2 ∂ν := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (.of_forall fun e => (norm_sq_eq_re_inner (𝕜 := ℂ) (u e)).symm)

/-- Orthogonal read axes spend at most the full section norm on the
outer Bochner space, with its original hard-energy and recoil measure. -/
theorem adjoint_outer_sq_le (apart : ∀ u u', ⟪read u, read' u'⟫_ℂ = 0)
    (v : Lp (Lp L.E 2 μ) 2 (volume : Measure (ℝ × Space3))) :
    ‖((extension J S read).toContinuousLinearMap.adjoint.compLpL
        2 (volume : Measure (ℝ × Space3))) v‖ ^ 2 +
      ‖((extension J' S read').toContinuousLinearMap.adjoint.compLpL
        2 (volume : Measure (ℝ × Space3))) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let ν := (volume : Measure (ℝ × Space3))
  let V := (extension J S read).toContinuousLinearMap
  let V' := (extension J' S read').toContinuousLinearMap
  let u := V.adjoint.compLpL 2 ν v
  let u' := V'.adjoint.compLpL 2 ν v
  change ‖u‖ ^ 2 + ‖u'‖ ^ 2 ≤ ‖v‖ ^ 2
  have hu := (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  have hu' := (Lp.memLp u').integrable_norm_pow (p := 2) (by decide)
  have hv := (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
  rw [lp_norm_sq u, lp_norm_sq u', lp_norm_sq v, ← integral_add hu hu']
  apply integral_mono_ae (hu.add hu') hv
  filter_upwards [V.adjoint.coeFn_compLpL v, V'.adjoint.coeFn_compLpL v] with e he he'
  change ‖u e‖ ^ 2 + ‖u' e‖ ^ 2 ≤ ‖v e‖ ^ 2
  change u e = V.adjoint (v e) at he
  change u' e = V'.adjoint (v e) at he'
  rw [he, he']
  exact adjoint_sq_le J S read J' read' apart (v e)

end QG.Scalar.Binding.OccupiedAxes
