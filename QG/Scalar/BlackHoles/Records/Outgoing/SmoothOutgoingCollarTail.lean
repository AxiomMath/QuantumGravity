import QG.Canonical.BlackHoles.ReferenceShell

/-! Finite union and asymptotic absorption for the literal collar observable. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH QG.Canonical.ReferenceShell

/-- The same one-leg test appearing in the canonical eight-leg tail. -/
def oneLegTail (c : Constants) (b : Radius) (m η : ℝ) (g : Shell 8 → ℝ)
    (i : Fin 8) : ℝ≥0∞ :=
  ∫⁻ y in {y : Shell 8 | η ≤ |‖y i‖ / m - b.b|},
    ENNReal.ofReal (‖position c b g y‖ ^ 2)

theorem collarTail_le_oneLegSum (c : Constants) (b : Radius) (m η : ℝ)
    (g : Shell 8 → ℝ) : collarTail c b m η g ≤ ∑ i, oneLegTail c b m η g i := by
  have hS : {y : Shell 8 | ∃ i, η ≤ |‖y i‖ / m - b.b|} =
      ⋃ i : Fin 8, {y : Shell 8 | η ≤ |‖y i‖ / m - b.b|} := by
    ext y
    simp
  rw [collarTail, hS]
  simpa only [oneLegTail, tsum_fintype] using
    lintegral_iUnion_le (fun i : Fin 8 => {y : Shell 8 | η ≤ |‖y i‖ / m - b.b|})
      (fun y => ENNReal.ofReal (‖position c b g y‖ ^ 2))

/-- A strictly larger power absorbs the fixed factor eight from the union. -/
theorem localized_of_oneLegTails {c : Constants} {b : Radius} {g : ℝ → Shell 8 → ℝ}
    (hnorm : ∀ᶠ m in atTop, (∫ y, ‖position c b (g m) y‖ ^ 2) = 1)
    (htail : ∀ η q : ℝ, 0 < η → 0 < q → ∀ᶠ m in atTop,
       ∀ i, oneLegTail c b m η (g m) i ≤ ENNReal.ofReal (m^(-q))) :
    Localized c b g := by
  refine ⟨hnorm, fun η q hη hq => ?_⟩
  filter_upwards [htail η (q + 1) hη (by linarith), eventually_ge_atTop (8 : ℝ)]
    with m hleg hm
  have hm' : 0 < m := by linarith
  refine (collarTail_le_oneLegSum c b m η (g m)).trans ?_
  refine (Finset.sum_le_sum fun i _ => hleg i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg hm'.le _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [neg_add, Real.rpow_add hm', Real.rpow_neg_one]
  rw [show (8 : ℝ) * (m ^ (-q) * m⁻¹) = m ^ (-q) * (8 / m) by ring]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hm'.le _) ((div_le_iff₀ hm').mpr (by simpa using hm))

end QG.Scalar.Records.SmoothOutgoingHard
