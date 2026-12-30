import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilation

/-! Uniform strong operator prices for dilation and its reciprocal. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The positive amplitude dilation bound in the strong phase norm. -/
theorem newtonPhaseDilation_norm_le {s : ℝ} (hs : 0 < s) :
    ‖newtonPhaseDilation hs‖ ≤
      (Real.sqrt s * (max 1 s⁻¹) ^ 2) * Real.sqrt (Fintype.card Component) := by
  unfold newtonPhaseDilation
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- One strong operator bound applies to (D_s) and (D_{s^{-1}}) on the whole scale interval. -/
theorem newton_dilation_cost (S : ℝ) : ∃ L : ℝ, 1 ≤ L ∧
    ∀ {s : ℝ} (hs : 1 ≤ s), s ≤ S →
      ‖newtonPhaseDilation (zero_lt_one.trans_le hs)‖ ≤ L ∧
      ‖newtonPhaseDilation (inv_pos.mpr (zero_lt_one.trans_le hs))‖ ≤ L := by
  let R := max 1 S
  let N := Real.sqrt (Fintype.card Component)
  let L := 1 + R ^ 2 * N
  have hR : 1 ≤ R := le_max_left _ _
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨L, hL, ?_⟩
  intro s hs hS
  have hs₀ := zero_lt_one.trans_le hs
  have hsR : s ≤ R := hS.trans (le_max_right _ _)
  have hi : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hRsq : R ≤ R ^ 2 := le_self_pow₀ hR (by decide)
  have hBudget : R ^ 2 * N ≤ L := le_add_of_nonneg_left zero_le_one
  constructor
  · refine (newtonPhaseDilation_norm_le hs₀).trans ?_
    rw [max_eq_left hi, one_pow, mul_one]
    exact (mul_le_mul_of_nonneg_right ((Real.sqrt_le_self_iff.mpr (Or.inr hs)).trans
      (hsR.trans hRsq)) hN).trans hBudget
  · refine (newtonPhaseDilation_norm_le (inv_pos.mpr hs₀)).trans ?_
    rw [inv_inv, max_eq_right hs]
    have hRoot : Real.sqrt s⁻¹ ≤ 1 := (Real.sqrt_le_sqrt hi).trans_eq Real.sqrt_one
    calc
      _ ≤ (1 * R ^ 2) * N := by gcongr
      _ ≤ L := by simpa only [one_mul] using hBudget

end QG.Scalar.Laboratory
