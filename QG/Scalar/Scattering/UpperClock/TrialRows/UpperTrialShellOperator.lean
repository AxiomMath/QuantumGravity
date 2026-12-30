import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellSum
import QG.Spectral.Gap

/-! The sum of trial shells gives a self-adjoint graph on the unchanged
free energy domain when the applied relative price is less than one. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral

variable {H : Hilbert} {a ζ : ℝ} (S : Spectrum H) (C : ℕ → Op H)

/-- Energy-local shell data before the second spectral block decision. -/
structure TrialShellBounds (a ζ : ℝ) : Prop where
  scale_pos : 0 < a
  price_nonneg : 0 ≤ ζ
  support : ∀ j, let P := S.P (trialShell a j); P*C j = C j ∧ C j*P = C j
  price : ∀ j, ‖C j‖ ≤ ζ*a*(2 : ℝ)^j/6
  symmetric : ∀ j, IsSelfAdjoint (C j)

namespace TrialShellBounds

variable {S C} (D : TrialShellBounds S C a ζ)

include D in
theorem summable (v : S.operator.domain) : Summable (fun j => C j v) :=
  (trialShellSum_relative D.scale_pos D.price_nonneg S C D.support D.price
    (show Graph S.operator v (S.operator v) from ⟨v.property,rfl⟩)).1

/-- Strong shell sum on the maximal free energy graph. -/
def interaction : S.operator.domain →ₗ[ℂ] H.E where
  toFun v := ∑' j, C j v
  map_add' v w := by
    simp only [Submodule.coe_add, map_add]
    rw [Summable.tsum_add (D.summable v) (D.summable w)]
  map_smul' scalar v := by
    change (∑' j, C j (scalar • (v : H.E))) = scalar • ∑' j, C j v
    simp only [map_smul]
    exact (D.summable v).tsum_const_smul scalar

/-- The complete shell sum added to the free energy on its original domain. -/
def operator : PartialOp H :=
  LinearPMap.mk S.operator.domain (S.operator.toFun + D.interaction)

theorem operator_domain : S.operator.domain = D.operator.domain := rfl

theorem operator_relative (v : S.operator.domain) :
    ‖D.operator v - S.operator v‖ ≤ ζ*‖S.operator v‖ := by
  change ‖(S.operator v + (∑' j, C j v)) - S.operator v‖ ≤ _
  rw [add_sub_cancel_left]
  exact (trialShellSum_relative D.scale_pos D.price_nonneg S C D.support D.price
    (show Graph S.operator v (S.operator v) from ⟨v.property,rfl⟩)).2

private theorem interaction_inner (v w : S.operator.domain) :
    ⟪D.interaction v, (w : H.E)⟫_ℂ = ⟪(v : H.E), D.interaction w⟫_ℂ := by
  have h₁ := ((D.summable v).hasSum.mapL (innerSL ℂ (w : H.E)))
  have h₂ := ((D.summable w).hasSum.mapL (innerSL ℂ (v : H.E)))
  rw [show ⟪D.interaction v, (w : H.E)⟫_ℂ =
    conj ⟪(w : H.E), D.interaction v⟫_ℂ from (inner_conj_symm _ _).symm]
  change conj ⟪(w : H.E), ∑' j, C j v⟫_ℂ = ⟪(v : H.E), ∑' j, C j w⟫_ℂ
  have h₁' := h₁.mapL Complex.conjCLE.toContinuousLinearMap
  have he : (fun j : ℕ => (innerSL ℂ (v : H.E)) (C j w)) =
      (fun j : ℕ => conj ⟪(w : H.E), C j v⟫_ℂ) := by
    funext j
    change ⟪(v : H.E), C j w⟫_ℂ = conj ⟪(w : H.E), C j v⟫_ℂ
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, (D.symmetric j).adjoint_eq]
  have h₃ : HasSum (fun j : ℕ => (innerSL ℂ (v : H.E)) (C j w))
      ⟪(v : H.E), ∑' j, C j w⟫_ℂ := h₂
  rw [he] at h₃
  exact h₁'.unique h₃

private theorem freeEnergy_selfAdjoint : IsSelfAdjoint S.operator :=
  S.real id measurable_id

theorem operator_symmetric : D.operator.IsFormalAdjoint D.operator := by
  intro v w
  change ⟪S.operator v + D.interaction v, (w : H.E)⟫_ℂ =
    ⟪(v : H.E), S.operator w + D.interaction w⟫_ℂ
  rw [inner_add_left, inner_add_right,
    (symmetricOfSelfAdjoint (freeEnergy_selfAdjoint (S := S))) v w, D.interaction_inner v w]

private theorem freeEnergy_shift_le {v w : H.E} (hv : Graph S.operator v w)
    {z : ℂ} (hz : z.re = 0) : ‖w‖ ≤ ‖w - z • v‖ := by
  have hs := (symmetricOfSelfAdjoint (freeEnergy_selfAdjoint (S := S)))
    ⟨v,hv.choose⟩ ⟨v,hv.choose⟩
  change ⟪S.operator ⟨v,hv.choose⟩,v⟫_ℂ = ⟪v,S.operator ⟨v,hv.choose⟩⟫_ℂ at hs
  rw [hv.choose_spec] at hs
  have hi : (⟪w,v⟫_ℂ).im = 0 := by
    have h := congrArg Complex.im ((inner_conj_symm v w).trans hs.symm)
    rw [Complex.conj_im] at h
    linarith
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, RCLike.re_to_complex, Complex.mul_re, hz, hi]
  linarith [sq_nonneg ‖z • v‖]

private theorem resolventDifference_bound {z : ℂ} {R : Op H}
    (hR : InverseAt S.operator z R) (hz : z.re = 0) (v : H.E) :
    ‖resolventDifference (A := S.operator) (T := D.operator) D.operator_domain hR v‖ ≤ ζ*‖v‖ := by
  let u : S.operator.domain := ⟨R v,(hR.graph v).choose⟩
  have hw : S.operator u = v + z • R v := (hR.graph v).choose_spec
  rw [resolventDifference_apply D.operator_domain hR]
  change ‖D.operator u - (v + z • R v)‖ ≤ _
  rw [← hw]
  have he := D.operator_relative u
  have h := freeEnergy_shift_le (S := S) (hR.graph v) hz
  rw [add_sub_cancel_right] at h
  rw [← hw] at h
  exact he.trans (mul_le_mul_of_nonneg_left h D.price_nonneg)

/-- Neumann inversion at the two conjugate shifts gives self-adjointness
on the exact free energy domain. -/
theorem operator_selfAdjoint (hζ : ζ < 1) : IsSelfAdjoint D.operator := by
  obtain ⟨R₁, h₁, _, _⟩ := inverseAtNonreal S (z := Complex.I) (by simp)
  obtain ⟨R₂, h₂, _, _⟩ := inverseAtNonreal S (z := star Complex.I) (by simp)
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_boundedResolventDifference (A := S.operator) (T := D.operator)
    D.operator_domain h₁ D.price_nonneg (D.resolventDifference_bound h₁ (by simp))
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_boundedResolventDifference (A := S.operator) (T := D.operator)
    D.operator_domain h₂ D.price_nonneg (D.resolventDifference_bound h₂ (by simp))
  obtain ⟨_,_,_,_,hT⟩ := perturbation_at_conj (A := S.operator) (T := D.operator) D.operator_domain (freeEnergy_selfAdjoint (S := S)).dense_domain
    D.operator_symmetric h₁ h₂ hB₁ (hb₁.trans_lt hζ) hB₂ (hb₂.trans_lt hζ)
  exact hT

end TrialShellBounds
end QG.Scalar.Scattering
