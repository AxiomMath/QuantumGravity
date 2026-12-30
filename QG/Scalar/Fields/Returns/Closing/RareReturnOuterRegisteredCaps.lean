import QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterInstalledOrder

/-! The registered outer map in Volume I's five-factor order. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering

variable {c : Constants} {x : Realized c}

/-- The original outer map inherits the low-count identity from its
actual signed factors. Taking the cap to be four applies in particular
to the vacuum and to singles at arbitrary free energy. -/
theorem rareReturn_outer_registered_low_count {N : ℕ}
    (Q U₀ Ug Sa Ss R : Unitary x.H x.H)
    (hQ : Q = (((U₀.symm.trans Ug).trans ((Sa.trans Ss).symm)).trans R.symm))
    (hFixed : ∀ V ∈ [U₀, Ug, Sa, Ss, R], ∀ v, finiteCount x N v → V v = v)
    {v : x.H.E} (hv : finiteCount x N v) :
    Q v = v ∧ Q.symm v = v := by
  exact rareReturn_outer_installed_product_fixes_window x.F.number U₀ Ug Sa Ss R Q hQ
    (hFixed U₀ (by simp)) (hFixed Ug (by simp)) (hFixed Sa (by simp))
    (hFixed Ss (by simp)) (hFixed R (by simp)) hv

/-- Positive energy support ratios for the five original inverse
factors give the affine inverse support law used by the fixed-head
response price, including the endpoint cap D = 0. -/
theorem rareReturn_outer_registered_inverse_cap
    (Q U₀ Ug Sa Ss R : Unitary x.H x.H)
    (hQ : Q = (((U₀.symm.trans Ug).trans ((Sa.trans Ss).symm)).trans R.symm))
    (hTransfer : ∀ V ∈ [R, Sa, Ss, Ug.symm, U₀], ∃ r > (0 : ℝ),
      ∀ D > (0 : ℝ), ∀ v, boundedEnergy x D v → boundedEnergy x (r * D) (V v)) :
    ∃ B ≥ (1 : ℝ), ∀ D ≥ (0 : ℝ), ∀ v,
      boundedEnergy x D v → boundedEnergy x (B * (1 + D)) (Q.symm v) := by
  obtain ⟨r₀, hr₀, h₀⟩ := hTransfer R (by simp)
  obtain ⟨r₁, hr₁, h₁⟩ := hTransfer Sa (by simp)
  obtain ⟨r₂, hr₂, h₂⟩ := hTransfer Ss (by simp)
  obtain ⟨r₃, hr₃, h₃⟩ := hTransfer Ug.symm (by simp)
  obtain ⟨r₄, hr₄, h₄⟩ := hTransfer U₀ (by simp)
  let B := r₄ * (r₃ * (r₂ * (r₁ * r₀)))
  refine ⟨max 1 B, le_max_left _ _, fun D hD v hv => ?_⟩
  have hPos : 0 < 1 + D := by linarith
  have hStart : boundedEnergy x (1 + D) v :=
    boundedEnergy_mono (by linarith) hv
  have hR := h₀ _ hPos _ hStart
  have hSa := h₁ _ (by positivity) _ hR
  have hSs := h₂ _ (by positivity) _ hSa
  have hUg := h₃ _ (by positivity) _ hSs
  have hU₀ := h₄ _ (by positivity) _ hUg
  have hCap : r₄ * (r₃ * (r₂ * (r₁ * (r₀ * (1 + D))))) = B * (1 + D) := by
    dsimp only [B]
    ring
  rw [hCap] at hU₀
  simpa only [hQ, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply] using boundedEnergy_mono
    (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) B) hPos.le) hU₀

end QG.Scalar.Fields
