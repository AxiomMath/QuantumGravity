import QG.Scalar.Laboratory.Communication.Probes.CenterLogPrices

/-! The uniform inverse-cube centre price at widths at least two. -/

noncomputable section

open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel (Space3)
open ScalarModel.Lab (Smoothing)

set_option autoImplicit false

/-- At wide scales the inverse-cube price persists through any number of
centre derivatives, with one additional inverse width per derivative. -/
theorem center_wide {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Smoothing → α → Space3 → E) (ρ w : α → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hf : ∀ R t, ContDiff ℝ ∞ (F R t))
    (price : ∀ R, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 2 ≤ ρ t → ∀ r,
      ‖F R t r‖ ≤ C * (ρ t) ^ (-3 : ℤ) * (1 + Real.log (ρ t)) ^ C * w t)
    (hD : ∀ R (e : Space3), ∃ (a : Fin 8 → ℝ) (P : Fin 8 → Smoothing),
      ∀ t r, ρ t • fderiv ℝ (F R t) r e = ∑ k, a k • F (P k) t r)
    (m : ℕ) (R : Smoothing) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 2 ≤ ρ t → ∀ r,
      (ρ t) ^ m * ‖iteratedFDeriv ℝ m (F R t) r‖ ≤
        C * (ρ t) ^ (-3 : ℤ) * (1 + Real.log (ρ t)) ^ C * w t := by
  let Wide := {t : α // 2 ≤ ρ t}
  let W (t : Wide) := (ρ t.val) ^ (-3 : ℤ) * w t.val
  let L (t : Wide) := 1 + Real.log (ρ t.val)
  have hρ (t : Wide) : 0 < ρ t.val := (by norm_num : (0 : ℝ) < 2).trans_le t.property
  have hW (t : Wide) : 0 ≤ W t := mul_nonneg (zpow_nonneg (hρ t).le _) (hw t.val)
  have hL (t : Wide) : 1 ≤ L t :=
    le_add_of_nonneg_right (Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans t.property))
  have hPrice (P : Smoothing) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Wide) r, ‖F P t.val r‖ ≤ C * (L t) ^ C * W t := by
    obtain ⟨C, hC, hBound⟩ := price P
    refine ⟨C, hC, fun t r => (hBound t.val t.property r).trans_eq ?_⟩
    dsimp only [L, W]
    ring
  have hTransition (P : Smoothing) (e : Space3) :
      ∃ (a : Fin 8 → ℝ) (Q : Fin 8 → Smoothing), ∀ (t : Wide) r,
        ρ t.val • fderiv ℝ (F P t.val) r e = ∑ k, a k • F (Q k) t.val r := by
    obtain ⟨a, Q, h⟩ := hD P e
    exact ⟨a, Q, fun t => h t.val⟩
  obtain ⟨C, _, hBound⟩ := center_log_prices (fun P (t : Wide) => F P t.val)
    (fun t => ρ t.val) W L hρ hW hL (fun P t => hf P t.val) hPrice hTransition m R
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), fun t ht r => ?_⟩
  let s : Wide := ⟨t, ht⟩
  calc
    (ρ t) ^ m * ‖iteratedFDeriv ℝ m (F R t) r‖ ≤ C * (L s) ^ C * W s := hBound s r
    _ ≤ max C 1 * (L s) ^ (max C 1) * W s := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) ?_ ?_ ?_) (hW s)
      · exact Real.rpow_le_rpow_of_exponent_le (hL s) (le_max_left _ _)
      · exact Real.rpow_nonneg (zero_le_one.trans (hL s)) _
      · exact zero_le_one.trans (le_max_right _ _)
    _ = _ := by
      dsimp only [s, L, W]
      ring

end QG.Scalar.Measurements.Laboratory
