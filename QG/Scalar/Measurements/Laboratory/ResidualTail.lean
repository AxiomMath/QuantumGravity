import QG.Scalar.Laboratory.Communication.Controllers.ChargeFit
import QG.Scalar.Measurements.Laboratory.Calendar

/-! The stage graph order and price eventually cover the registered residual. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson

set_option autoImplicit false

/-- Fix the residual order, then let the stage absorb it and its price. -/
theorem eventual_residual_price {c : Constants} {x : Realized c}
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ m : ℕ, ∀ᶠ k : ℕ in atTop, m ≤ graphOrder k ∧ ChargeResidualBound x m ((k : ℝ) + 1) := by
  obtain ⟨m, K, hK, hResidual⟩ := residual_chargeGraphs_of_priceSq orders S hF
  have hLarge : ∀ᶠ k : ℕ in atTop, K ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop K
  refine ⟨m, ?_⟩
  filter_upwards [eventually_ge_atTop m, hLarge] with k hm hk
  refine ⟨hm.trans (Nat.le_add_right k 5), ?_⟩
  intro E z B hPrice
  obtain ⟨e, p, he, hp, hBound⟩ := hResidual E z hPrice
  refine ⟨e, p, he, hp, hBound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_pow K, mul_pow ((k : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hK.le (hk.trans (le_add_of_nonneg_right zero_le_one)) 2) (sq_nonneg B))
    (by positivity)

end QG.Scalar.Measurements.Laboratory
