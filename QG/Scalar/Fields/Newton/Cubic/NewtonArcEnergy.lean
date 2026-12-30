import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! Uniform energy continuity on a bounded Newton label ball. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

private theorem arcEnergy_weight_zero (y : Amp) : xWeight 0 y = y := by
  funext p
  simp [xWeight, weightedAmp]

/-- A single order-`n` label tolerance controls the energy displacement at
orders zero and two, and the change in the squared energy norm. -/
theorem newton_arc_energy (c : Constants) {n : ℕ} (hn : 3 ≤ n)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ κ > (0 : ℝ), ∀ {x f : Amp}, Amplitude x → Amplitude f →
      Amplitude (weightAmp (labelWeight n) x) →
      Amplitude (weightAmp (labelWeight n) f) →
      normAmp (weightAmp (labelWeight n) x) ≤ D →
      normAmp (weightAmp (labelWeight n) f) ≤ D →
      normAmp (weightAmp (labelWeight n) (f - x)) ≤ κ →
      Amplitude (toEnergy c x) ∧ Amplitude (toEnergy c f) ∧
        normAmp (toEnergy c f - toEnergy c x) ≤ ε ∧
        xNorm 2 (toEnergy c f - toEnergy c x) ≤ ε ∧
        |normAmp (toEnergy c f)^2 - normAmp (toEnergy c x)^2| ≤ ε := by
  let S := Real.sqrt c.hbar
  have hS : 0 < S := Real.sqrt_pos.2 c.quantum
  let R := 2 * (S * D)
  have hR : 0 ≤ R := by
    dsimp only [R]
    positivity
  have hDen : 0 < 1 + R := by positivity
  let η := ε / (1 + R)
  have hη : 0 < η := div_pos hε hDen
  have hηSmall : η ≤ ε := div_le_self hε.le (by linarith)
  have hκEq : S * (η / S) = η := by rw [mul_comm, div_mul_cancel₀ _ hS.ne']
  have hEnergy {m : ℕ} (hm : m + 1 ≤ n) {a : Amp} (ha : Amplitude a)
      (haW : Amplitude (weightAmp (labelWeight n) a)) :
      X m (toEnergy c a) ∧
        xNorm m (toEnergy c a) ≤ S * normAmp (weightAmp (labelWeight n) a) := by
    obtain ⟨hw, hLower⟩ := QG.Scalar.Laboratory.newton_lower_label hm ha haW
    obtain ⟨hX, hBound⟩ := QG.Scalar.Laboratory.newton_energy_label c m ha hw
    exact ⟨hX, hBound.trans (mul_le_mul_of_nonneg_left hLower hS.le)⟩
  refine ⟨η / S, div_pos hη hS, ?_⟩
  intro x f hx hf hxW hfW hxD hfD hNear
  have hn₀ : 0 + 1 ≤ n := by omega
  obtain ⟨hxE, hxBound⟩ := hEnergy hn₀ hx hxW
  obtain ⟨hfE, hfBound⟩ := hEnergy hn₀ hf hfW
  simp only [X, xNorm, arcEnergy_weight_zero] at hxE hfE hxBound hfBound
  have hDiffW : Amplitude (weightAmp (labelWeight n) (f - x)) := by
    rw [weightAmp_sub]
    exact amplitude_sub hfW hxW
  have hSub : toEnergy c (f - x) = toEnergy c f - toEnergy c x := by
    funext p
    exact smul_sub _ _ _
  have hCost : S * normAmp (weightAmp (labelWeight n) (f - x)) ≤ η :=
    (mul_le_mul_of_nonneg_left hNear hS.le).trans_eq hκEq
  have hDiff₀ := (hEnergy hn₀ (amplitude_sub hf hx) hDiffW).2.trans hCost
  have hDiff₂ := (hEnergy hn (amplitude_sub hf hx) hDiffW).2.trans hCost
  rw [xNorm, arcEnergy_weight_zero, hSub] at hDiff₀
  rw [hSub] at hDiff₂
  refine ⟨hxE, hfE, hDiff₀.trans hηSmall, hDiff₂.trans hηSmall, ?_⟩
  have hNorms : normAmp (toEnergy c f) + normAmp (toEnergy c x) ≤ R := by
    change _ ≤ 2 * (S * D)
    rw [two_mul]
    exact add_le_add (hfBound.trans (mul_le_mul_of_nonneg_left hfD hS.le))
      (hxBound.trans (mul_le_mul_of_nonneg_left hxD hS.le))
  have hAbs := abs_norm_sub_norm_le (ampLp (toEnergy c f)) (ampLp (toEnergy c x))
  rw [ampLp_norm hfE, ampLp_norm hxE, ← ampLp_sub hfE hxE,
    ampLp_norm (amplitude_sub hfE hxE)] at hAbs
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc
    _ ≤ R * η := mul_le_mul hNorms (hAbs.trans hDiff₀) (abs_nonneg _) hR
    _ ≤ (1 + R) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    _ = ε := by
      change (1 + R) * (ε / (1 + R)) = ε
      rw [mul_comm, div_mul_cancel₀ _ hDen.ne']

end QG.Scalar.Fields
