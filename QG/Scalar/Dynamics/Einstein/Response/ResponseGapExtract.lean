import QG.Scalar.Dynamics.Radiation.Shares.BroadShareStage

/-! Extraction at the cone defect threshold for high response clocks. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Radiation

set_option autoImplicit false

/-- The high clock bounds survive extraction onto one side of the cone
defect threshold. The small-defect branch also has the selected lower
bound on the scaled energy. -/
theorem response_gap_extract {c : Constants} {W : Canonical.RadialDelay.Windows}
    {L : ℕ → ℝ} {x : ℕ → Amp} (hL : Tendsto L atTop atTop)
    (hE : ∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage W (L n))^(-6:ℝ) < E ∧ (L n)^(99/100:ℝ) ≤ L n * E) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x (ψ n)))^2
        (broadShareStage W (L (ψ n)))^(-6:ℝ) < E ∧ (L (ψ n))^(99/100:ℝ) ≤ L (ψ n) * E) ∧
      ((∀ᶠ n in atTop, let y := toEnergy c (x (ψ n))
        let d := L (ψ n) * xNorm 0 y^2
        (L (ψ n))^(99/100:ℝ) / 4 ≤ d ∧
          d - ‖L (ψ n) • flux y‖ ≤ (L (ψ n))^(95/100:ℝ)) ∨
      (∀ᶠ n in atTop, let y := toEnergy c (x (ψ n))
        (L (ψ n))^(95/100:ℝ) < L (ψ n) * xNorm 0 y^2 - ‖L (ψ n) • flux y‖)) := by
  let defect (n : ℕ) := L n * xNorm 0 (toEnergy c (x n))^2 - ‖L n • flux (toEnergy c (x n))‖
  by_cases hSmall : ∀ᶠ n in atTop, defect n ≤ (L n)^(95/100:ℝ)
  · refine ⟨id, strictMono_id, hE, Or.inl ?_⟩
    filter_upwards [hE, hL.eventually_ge_atTop (0 : ℝ), hSmall] with n hn hnL hGap
    exact ⟨(div_le_self (Real.rpow_nonneg hnL _) (by norm_num)).trans hn.2, hGap⟩
  · have hLarge : ∃ᶠ n in atTop, (L n)^(95/100:ℝ) < defect n := by
      simpa only [not_le] using not_eventually.mp hSmall
    obtain ⟨ψ, hψ, hGap⟩ := extraction_of_frequently_atTop hLarge
    exact ⟨ψ, hψ, hψ.tendsto_atTop.eventually hE, Or.inr (Eventually.of_forall hGap)⟩

end QG.Scalar.Dynamics.Einstein
