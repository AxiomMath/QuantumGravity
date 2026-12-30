import QG.Canonical.FirstOrder

/-! Stability of the canonical auxiliary inverse under a perturbation of
its mixed Dirichlet form. -/

noncomputable section

namespace QG.Scalar.Geometry

open QG.ScalarModel

/-- The mixed directional Hessian used by `InverseBound`. -/
def auxiliaryHessian (F : Aux → ℝ) (a v w : Aux) : ℝ :=
  deriv (fun t : ℝ => deriv (fun s : ℝ => F (a + t • v + s • w)) 0) 0

/-- An upper bound on the difference in the mixed Dirichlet form norm. -/
def DirichletFormClose (F G : Aux → ℝ) (a b : Aux) (δ : ℝ) : Prop :=
  ∀ v, variation v → ∀ w, variation w →
    |auxiliaryHessian F a v w - auxiliaryHessian G b v w| ≤ δ * dirichlet v * dirichlet w

theorem dirichlet_nonneg (a : Aux) : 0 ≤ dirichlet a := Real.sqrt_nonneg _

/-- A perturbation below the inverse margin preserves the two-sided estimate. -/
theorem inverseBound_stable {F G : Aux → ℝ} {a b : Aux} {C δ : ℝ}
    (h : InverseBound G b C) (hδ : 0 ≤ δ) (hsmall : C * δ < 1)
    (hclose : DirichletFormClose F G a b δ) :
    InverseBound F a (max (C + δ) (C / (1 - C * δ))) := by
  let K := max (C + δ) (C / (1 - C * δ))
  have hK : 0 < K := (add_pos_of_pos_of_nonneg h.1 hδ).trans_le (le_max_left _ _)
  have hmargin : 0 < 1 - C * δ := sub_pos.mpr hsmall
  refine ⟨hK, fun v hv => ?_⟩
  obtain ⟨hup, w, hw, hw₁, hlow⟩ := h.2 v hv
  refine ⟨fun u hu => ?_, w, hw, hw₁, ?_⟩
  · change |auxiliaryHessian F a v u| ≤ K * dirichlet v * dirichlet u
    calc
      _ ≤ |auxiliaryHessian G b v u| +
          |auxiliaryHessian F a v u - auxiliaryHessian G b v u| := by
            simpa only [sub_zero, add_comm] using
              abs_sub_le (auxiliaryHessian F a v u) (auxiliaryHessian G b v u) 0
      _ ≤ C * dirichlet v * dirichlet u + δ * dirichlet v * dirichlet u :=
        add_le_add (hup u hu) (hclose v hv u hu)
      _ = (C + δ) * dirichlet v * dirichlet u := by ring
      _ ≤ K * dirichlet v * dirichlet u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (dirichlet_nonneg v))
          (dirichlet_nonneg u)
  · change dirichlet v ≤ K * |auxiliaryHessian F a v w|
    have herror := (hclose v hv w hw).trans
      (mul_le_of_le_one_right (mul_nonneg hδ (dirichlet_nonneg v)) hw₁)
    have htri : |auxiliaryHessian G b v w| ≤
        |auxiliaryHessian F a v w| + δ * dirichlet v := by
      have ht := abs_sub_le (auxiliaryHessian G b v w) (auxiliaryHessian F a v w) 0
      rw [sub_zero, sub_zero, abs_sub_comm, add_comm] at ht
      exact ht.trans (add_le_add_right herror _)
    have hlow' : dirichlet v ≤ C * |auxiliaryHessian G b v w| := hlow
    have hnew := hlow'.trans (mul_le_mul_of_nonneg_left htri h.1.le)
    have hdiv : dirichlet v ≤ (C / (1 - C*δ)) * |auxiliaryHessian F a v w| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hmargin]
      linarith only [hnew]
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end QG.Scalar.Geometry
