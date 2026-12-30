import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicShellForm
import QG.Boson.Removal.Bounded

/-! Bounded operator realization of the doubly summable physical window form. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Recognition

/-- A bounded, iterated matrix-element sum represents a single bounded
operator. The summability assumptions apply to the scalar rows, so no
global operator-norm bound on the individual Fock sectors is needed. -/
theorem wickVertexDyadic_windowBilin {H : Hilbert} {ι κ : Type*} {τ : Type*}
    [Fintype τ] (B : τ → ι → κ → Op H) {K : ℝ} (hK : 0 ≤ K)
    (hInner : ∀ t i (u v : H.E), Summable fun j => ⟪u, B t i j v⟫_ℂ)
    (hOuter : ∀ t (u v : H.E), Summable fun i => ∑' j, ⟪u, B t i j v⟫_ℂ)
    (hForm : ∀ u v : H.E, ‖∑ t, ∑' i, ∑' j, ⟪u, B t i j v⟫_ℂ‖ ≤ K * ‖u‖ * ‖v‖) :
    ∃ U : Op H, ‖U‖ ≤ K ∧
      ∀ u v : H.E, ⟪u, U v⟫_ℂ = ∑ t, ∑' i, ∑' j, ⟪u, B t i j v⟫_ℂ := by
  let F (u v : H.E) : ℂ := ∑ t, ∑' i, ∑' j, ⟪u, B t i j v⟫_ℂ
  have hAdd₁ (u₁ u₂ v : H.E) : F (u₁ + u₂) v = F u₁ v + F u₂ v := by
    unfold F
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [inner_add_left, (hInner t _ u₁ v).tsum_add (hInner t _ u₂ v)]
    exact (hOuter t u₁ v).tsum_add (hOuter t u₂ v)
  have hSmul₁ (z : ℂ) (u v : H.E) : F (z • u) v = conj z * F u v := by
    unfold F
    simp_rw [inner_smul_left, tsum_mul_left, Finset.mul_sum]
  have hAdd₂ (u v₁ v₂ : H.E) : F u (v₁ + v₂) = F u v₁ + F u v₂ := by
    unfold F
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [map_add, inner_add_right, (hInner t _ u v₁).tsum_add (hInner t _ u v₂)]
    exact (hOuter t u v₁).tsum_add (hOuter t u v₂)
  have hSmul₂ (z : ℂ) (u v : H.E) : F u (z • v) = z * F u v := by
    unfold F
    simp_rw [map_smul, inner_smul_right, tsum_mul_left, Finset.mul_sum]
  let L : H.E →ₗ⋆[ℂ] H.E →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) F
      hAdd₁ (by simpa only [starRingEnd_apply, smul_eq_mul] using hSmul₁)
      hAdd₂ (by simpa only [RingHom.id_apply, smul_eq_mul] using hSmul₂)
  let A := InnerProductSpace.continuousLinearMapOfBilin (L.mkContinuous₂ K hForm)
  let U := ContinuousLinearMap.adjoint A
  have hU (u v : H.E) : ⟪u, U v⟫_ℂ = F u v := by
    change ⟪u, ContinuousLinearMap.adjoint A v⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ u v
  refine ⟨U, U.opNorm_le_bound hK ?_, hU⟩
  intro v
  by_cases h : U v = 0
  · rw [h, norm_zero]
    positivity
  · have hNorm := hForm (U v) v
    change ‖F (U v) v‖ ≤ K * ‖U v‖ * ‖v‖ at hNorm
    rw [← hU, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      pow_two, mul_right_comm] at hNorm
    exact le_of_mul_le_mul_right hNorm (norm_pos_iff.mpr h)

end QG.Scalar.Fields
