import QG.ScalarModel.Canonical

/-! Expectations of a reset state on an isometric column decomposition. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Canonical.Spares
open QG.ScalarModel
open scoped Classical

variable {H : Hilbert} {ι : Type}

def reset (T : Columns H ι) (z : ι) (v : H.E) (ρ : State H) : Prop :=
  ∀ B, ρ.read B = ∑' a, ev (T.V z ((T.V a).toContinuousLinearMap.adjoint v)) B

private theorem adjoint_on_column (T : Columns H ι) (i : ι) (u : T.rem.E) :
    (T.V i).toContinuousLinearMap.adjoint (T.V i u) = u := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (T.V i).inner_map_map w u

private theorem adjoint_off_column (T : Columns H ι) {i z : ι} (hiz : i ≠ z) (u : T.rem.E) :
    (T.V i).toContinuousLinearMap.adjoint (T.V z u) = 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  exact T.orthogonal i z hiz w u

variable {T : Columns H ι} {z : ι} {v : H.E} {ρ : State H}

theorem reset_column_mass (h : reset T z v ρ) (i : ι) :
    T.read ρ i i = if i = z then 1 else 0 := by
  by_cases hiz : i = z
  · subst i
    rw [ite_eq_left rfl]
    let V := (T.V z).toContinuousLinearMap
    change ρ.read (V.comp V.adjoint) = 1
    have he : ρ.read (V.comp V.adjoint) = ρ.read (1 : Op H) := by
      rw [h (V.comp V.adjoint), h (1 : Op H)]
      apply tsum_congr
      intro a
      let u := (T.V a).toContinuousLinearMap.adjoint v
      change ⟪T.V z u, T.V z (V.adjoint (T.V z u))⟫_ℂ = ⟪T.V z u, T.V z u⟫_ℂ
      rw [adjoint_on_column T z u]
    rw [he]
    simpa only [Density.read, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_one] using
      (Complex.hasSum_ofReal.mpr ρ.trace_one).tsum_eq
  · rw [ite_eq_right hiz, Columns.read, h _]
    simp only [ev, ContinuousLinearMap.comp_apply, adjoint_off_column T hiz,
      map_zero, inner_zero_right, tsum_zero]

theorem reset_compression (h : reset T z v ρ) (B : Op H) :
    let E := (T.V z).toContinuousLinearMap.comp (T.V z).toContinuousLinearMap.adjoint
    ρ.read B = ρ.read (E * B * E) := by
  let V := (T.V z).toContinuousLinearMap
  let E := V.comp V.adjoint
  change ρ.read B = ρ.read (E * B * E)
  have hAdj : E.adjoint = E := by
    simp only [E, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  rw [h B, h (E * B * E)]
  apply tsum_congr
  intro a
  let u := (T.V a).toContinuousLinearMap.adjoint v
  have hFix : E (T.V z u) = T.V z u := congrArg (T.V z) (adjoint_on_column T z u)
  change ⟪T.V z u, B (T.V z u)⟫_ℂ = ⟪T.V z u, E (B (E (T.V z u)))⟫_ℂ
  rw [hFix, ← E.adjoint_inner_left, hAdj, hFix]

theorem reset_marginal (h : reset T z v ρ) (A : Op T.rem) :
    ρ.read ((T.V z).toContinuousLinearMap.comp (A.comp (T.V z).toContinuousLinearMap.adjoint)) =
      ∑' a, ev ((T.V a).toContinuousLinearMap.adjoint v) A := by
  rw [h _]
  apply tsum_congr
  intro a
  let u := (T.V a).toContinuousLinearMap.adjoint v
  change ⟪T.V z u, T.V z (A ((T.V z).toContinuousLinearMap.adjoint (T.V z u)))⟫_ℂ =
    ⟪u, A u⟫_ℂ
  rw [adjoint_on_column, (T.V z).inner_map_map]

end QG.Canonical.Spares
