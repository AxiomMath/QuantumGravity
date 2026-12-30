import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCharge

/-! Subpower prices for the centred charge on fitted columns. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Scalar.Laboratory Radiation
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn

set_option autoImplicit false

/-- When the amplitude bounds the inverse scale, the fitted column has
a centred charge bound linear in that amplitude at a subpower price. -/
theorem charge_scaled_subpower {c : Constants} {x : Realized c} (F : Factors x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (L b A : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hA : subpower atTop L A 0)
    (y grad : ℕ → Amp) (fitted : ℕ → ℝ) (u : ℕ → x.H.E) (R : ℕ → Prop)
    (hFit : ∀ᶠ n in atTop, R n →
      1 ≤ L n ∧ (L n)⁻¹ ≤ b n ∧ SmoothEnergy (y n) ∧ Amplitude (toAmp c (y n)) ∧
      X 2 (grad n) ∧ xNorm 2 (grad n) + normAmp (toAmp c (y n)) + xNorm 2 (y n) ≤ A n * b n ∧
      let v := (fittedFrame F S (L n) 1 (y n)).symm (u n)
      (S.fock c.hbar).energy.graphBound 1 v (A n) ∧
        ClockRawTimeComparison F S (L n) 1 (y n) (grad n) (fitted n) v 0 (A n * b n)) :
    ∃ T : ℕ → ℝ, subpower atTop L T 0 ∧ ∀ᶠ n in atTop, R n →
      CenteredChargeBound x (L n • (fitted n, flux (y n))) (u n) (T n * b n) := by
  obtain ⟨K, hK, hColumn⟩ := fitted_charge_column F S hF
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hConst (C : ℝ) : subpower atTop L (fun _ => C) 0 := by
    intro ε hε
    simpa only [zero_add, Function.comp_apply] using
      ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop |C|
  have hQuadratic := closing_pair_subpower_mul hL (hConst K) (closing_pair_subpower_mul hL hA hA)
  have hLinear := closing_pair_subpower_mul hL (hConst 2) hA
  let T (n : ℕ) := |K * (A n * A n)| + |2 * A n|
  refine ⟨T, subpower_zero_add hL hQuadratic hLinear, ?_⟩
  filter_upwards [hFit] with n hn
  intro hR
  obtain ⟨hLn, hb, hy, hAmp, hGrad, hLabel, hGraph, hTime⟩ := hn hR
  have hL₀ := zero_lt_one.trans_le hLn
  have hb₀ : 0 ≤ b n := (inv_nonneg.mpr hL₀.le).trans hb
  have hAn : 0 ≤ A n := (norm_nonneg hGraph.choose).trans hGraph.choose_spec.2
  apply (hColumn hL₀ (y n) (grad n) (fitted n) hy hAmp hGrad (u n)
    (mul_nonneg hAn hb₀) hGraph hTime).mono
  calc
    _ ≤ (K * (A n * b n) + b n) * A n + A n * b n := add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hLabel hK₀) hb) hAn) le_rfl
    _ = (K * (A n * A n) + 2 * A n) * b n := by ring
    _ ≤ T n * b n := mul_le_mul_of_nonneg_right (add_le_add (le_abs_self _) (le_abs_self _)) hb₀

end QG.Scalar.Dynamics.Einstein
