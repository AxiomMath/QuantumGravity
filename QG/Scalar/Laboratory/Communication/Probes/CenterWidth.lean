import QG.Scalar.Laboratory.Communication.Probes.CenterLogPrices
import QG.Scalar.Laboratory.Communication.Probes.CenterApplied

/-! Smoothness and derivative convergence at a fixed positive centre width. -/

open Filter
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel (Space3)
open ScalarModel.Lab (Smoothing)

set_option autoImplicit false

/-- Uniform order-zero cut bounds and the finite profile transitions give
smoothness of the pointwise limit and convergence of every centre derivative. -/
theorem center_width {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Smoothing → ℕ → Space3 → E) (G : Smoothing → Space3 → E)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ R n, ContDiff ℝ ∞ (F R n))
    (h : ∀ R r, Tendsto (fun n => F R n r) atTop (𝓝 (G R r)))
    (b : ∀ R, ∃ K : ℝ, 0 ≤ K ∧ ∀ n r, ‖F R n r‖ ≤ K)
    (hD : ∀ R (e : Space3), ∃ (a : Fin 8 → ℝ) (P : Fin 8 → Smoothing),
      ∀ (n : ℕ) r, (ρ + (n + 1 : ℝ)⁻¹) • fderiv ℝ (F R n) r e = ∑ k, a k • F (P k) n r)
    (R : Smoothing) :
    ContDiff ℝ ∞ (G R) ∧ ∀ m : ℕ, ∀ r,
      Tendsto (fun n => iteratedFDeriv ℝ m (F R n) r) atTop
        (𝓝 (iteratedFDeriv ℝ m (G R) r)) := by
  apply center_applied (F R) (G R) (hf R) (h R) hρ
  intro m
  let δ (n : ℕ) : ℝ := ρ + (n + 1 : ℝ)⁻¹
  have hδ (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    positivity
  have price (P : Smoothing) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ n r, ‖F P n r‖ ≤ C * (1 : ℝ) ^ C * 1 := by
    simpa only [Real.one_rpow, mul_one] using b P
  obtain ⟨C, _, hC⟩ := center_log_prices F δ (fun _ => 1) (fun _ => 1)
    hδ (fun _ => zero_le_one) (fun _ => le_rfl) hf price hD m R
  exact ⟨C, by simpa only [δ, Real.one_rpow, mul_one] using hC⟩

end QG.Scalar.Measurements.Laboratory
