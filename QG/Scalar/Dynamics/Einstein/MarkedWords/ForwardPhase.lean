import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion

noncomputable section

open Filter
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel

set_option autoImplicit false

/-- Multiply a cut unitary by a scalar of unit norm. -/
def phasedCut {H : Hilbert} (U : Unitary H H) (ω : ℂ) (hω : ‖ω‖ = 1) : Unitary H H where
  toLinearEquiv := U.toLinearEquiv.trans
    (LinearEquiv.smulOfNeZero ℂ H.E ω (norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)))
  norm_map' v := by
    change ‖ω • U v‖ = ‖v‖
    rw [norm_smul, hω, one_mul, U.norm_map]

@[simp] theorem phasedCut_apply {H : Hilbert} (U : Unitary H H) (ω : ℂ) (hω : ‖ω‖ = 1)
    (v : H.E) : phasedCut U ω hω v = ω • U v := rfl

@[simp] theorem phasedCut_symm_apply {H : Hilbert} (U : Unitary H H) (ω : ℂ) (hω : ‖ω‖ = 1)
    (v : H.E) : (phasedCut U ω hω).symm v = conj ω • U.symm v := by
  change U.symm (ω⁻¹ • v) = _
  rw [map_smul, Complex.inv_eq_conj hω]

/-- Applying the same scalar phase to both comparisons preserves the
remainder norm and multiplies the correction by that phase. -/
theorem ForwardExpansion.phase {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    {U V : ℕ → Unitary H H} (h : ForwardExpansion E L U V)
    {ω : ℕ → ℂ} (hω : ∀ n, ‖ω n‖ = 1) :
    ForwardExpansion E L (fun n => phasedCut (U n) (ω n) (hω n))
      (fun n => phasedCut (V n) (ω n) (hω n)) := by
  intro v hv a ha
  obtain ⟨u, hu, hErr⟩ := h v hv a ha
  refine ⟨fun n => ω n • u n, hu.smul zero_le_one (.of_forall fun n => (hω n).le), ?_⟩
  filter_upwards [hErr] with n hn
  rw [phasedCut_apply, phasedCut_apply, smul_comm ((L n : ℂ)⁻¹) (ω n),
    ← smul_sub, ← smul_sub, norm_smul, hω n, one_mul]
  exact hn

end QG.Scalar.Dynamics.Einstein
