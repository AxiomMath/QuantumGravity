import QG.Approximation.Regulators.PolynomialProducts
import QG.Approximation.Regulators.MixedCost

/-! The input number order is fixed before choosing the error scale. Arbitrarily small positive input damping is sufficient for all the successive graphs. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {g s : ℕ} {a R hbar : ℝ} (hh : 0 < hbar)
    (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
local notation "b" => occupationBasis hh U

theorem polynomial_test (w u k m : ℕ) (hu : 1 ≤ u)
    (C : ℝ) (D : ℕ → ℝ) (ha : 0 < a) (hr : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {δ T V E F}, CloseEnergy b w u C D δ T V E F →
      ∀ {x y Y}, InPower b (productOrder u k m) y Y →
      InPower b (productOrder u k m) (x-y) (δ * Y) →
      MixedCost hh U E F x y k m a R (K * δ * max 1 Y) := by
  obtain ⟨A,hA,he⟩ := polynomial_products hh U w u k m hu C D hr
  obtain ⟨M,hM,hb⟩ := regularizer_number hh U ha (productOrder u k m)
  let K := A * max 1 M
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have h₁ : A ≤ K := le_mul_of_one_le_right hA'.le (le_max_left _ _)
  have h₂ : A*M ≤ K := mul_le_mul_of_nonneg_left (le_max_right _ _) hA'.le
  have hK := hA'.trans_le h₁
  refine ⟨K,hK,?_⟩
  intro δ T V E F h x y Y hy hx
  have hd := h.error.nonneg
  have hY := hy.nonneg
  refine ⟨by positivity,fun B l hl hc => ?_,fun B l hl hc v => ?_⟩
  · obtain ⟨z,t,hz,ht,_,hd'⟩ := he h B l hl hc hy hx
    exact ⟨z,t,hz,ht,hd'.mono (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hd)
      (le_max_right _ _) hY (by positivity))⟩
  have hreg : InPower b (productOrder u k m) (regularizer hh U a v) (M * ‖v‖) := by
    rw [InPower,numberScale,shiftLevel_spectrum]
    exact hb v
  obtain ⟨z,t,hz,ht,_,hd'⟩ := he h B l hl hc hreg (x := regularizer hh U a v)
    (by rw [sub_self]; exact .zero _ _ (by positivity))
  refine ⟨z,t,hz,ht,hd'.mono ?_⟩
  rw [show A*δ*(M*‖v‖) = A*M*δ*‖v‖ by ring]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h₂ hd).trans
    (le_mul_of_one_le_right (by positivity) (le_max_left _ _))) (norm_nonneg _)

end QG.Approximation
