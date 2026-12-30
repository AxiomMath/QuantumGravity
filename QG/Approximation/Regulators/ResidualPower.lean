import QG.Approximation.Regulators.EnergyPowers

/-! If a vector and the residual of its eigenvalue equation are small, every energy power is small. Applied to two oriented ground vectors this avoids a common spectral contour. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {A : Spectrum H} {κ C M δ : ℝ} {D : ℕ → ℝ} {x y : H.E}

def residualCost (C M : ℝ) (D : ℕ → ℝ) : ℕ → ℝ
  | 0 => M
  | p+1 => (1+C) * residualCost C M D p + D p

theorem residualCost_nonneg (hc : 0 ≤ C) (hm : 0 ≤ M) (hd : ∀ p, 0 ≤ D p) (p : ℕ) :
    0 ≤ residualCost C M D p := by
  induction p with
  | zero => exact hm
  | succ p ih =>
    rw [residualCost]
    exact add_nonneg (mul_nonneg (by positivity) ih) (hd _)

theorem residual_power (hA : A.nonnegative) (hκ : |κ| ≤ C) (hx : ‖x‖ ≤ M * δ)
    (he : Graph A.operator x (κ • x + y)) (hy : ∀ p : ℕ, A.graphBound p y (D p * δ))
    (p : ℕ) : A.graphBound p x (residualCost C M D p * δ) := by
  induction p with
  | zero => exact ⟨x,(energy_zero _ _ _).mpr rfl,hx⟩
  | succ p ih =>
    obtain ⟨v,hv,hv'⟩ := ih
    obtain ⟨w,hw,hw'⟩ := hy p
    refine ⟨(1+κ) • v + w,(energy_succ hA p _ _).mpr ⟨_,he,?_⟩,?_⟩
    · rw [← add_assoc,show x + κ • x = (1+κ) • x by rw [add_smul,one_smul]]
      exact add_input (real_input hv (1+κ)) hw
    have hle := (norm_add_le (1:ℝ) κ).trans
      (add_le_add (norm_one (α := ℝ)).le (Real.norm_eq_abs _ ▸ hκ))
    rw [residualCost,add_mul,mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ hw')
    rw [norm_smul]
    exact mul_le_mul hle hv' (norm_nonneg _) ((norm_nonneg _).trans hle)

end QG.Approximation
