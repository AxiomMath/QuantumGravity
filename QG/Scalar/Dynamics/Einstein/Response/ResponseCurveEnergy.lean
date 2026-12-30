import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseEnergyLabel

/-! Strength derivative bounds in order-zero energy coordinates. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel
open Canonical.BH.RegularFlow (coordinates)

set_option autoImplicit false

variable {G : ℕ → ℝ} {x : ℕ → ℝ → Amp}

/-- The order-one label price multiplied by `√ℏ` controls the curve in energy coordinates. -/
theorem ResponseCurve.energy (h : ResponseCurve G x) (c : Constants) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ u, |u| < responseWidth (G n) →
      ResponseCurveBound (G n) D (fun t => coordinates 0 (toEnergy c (x n t))) u := by
  obtain ⟨A, hNorm, hApply⟩ := response_energy_label c
  obtain ⟨D, hD, hPrice⟩ := h.price 1
  refine ⟨Real.sqrt c.hbar * D, mul_nonneg (Real.sqrt_nonneg _) hD, ?_⟩
  filter_upwards [h.regular, hPrice] with n hn hp u hu
  apply ((hp u hu).map A hNorm (Real.sqrt_nonneg _)).congr
  filter_upwards [response_near hu] with t ht
  exact hApply (hn t ht).1 ((hn t ht).2 1).1

end QG.Scalar.Dynamics.Einstein
