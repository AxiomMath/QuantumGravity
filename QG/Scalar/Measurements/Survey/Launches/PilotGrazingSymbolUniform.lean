import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingQuantizedSymbol

/-! Scale-uniform derivative bounds for a rescaled order-zero grazing symbol. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open scoped ContDiff

set_option autoImplicit false

/-- Outside the rescaled strip, the momentum weight absorbs the scale loss. -/
theorem pilotGrazingSymbolUniform (k : ℕ) {c : ℝ} (hc : 0 < c)
    (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ (m' : ℕ → ℕ) (T' : ℕ → ℝ), (∀ n, 0 ≤ T' n) ∧
    ∀ {l : ℝ}, 1 ≤ l → ∀ (R : Space3 × Space3 → ℂ),
    PilotGrazingSymbolBounds l c k 0 m T R →
    let D := pilotGrazingScaledSymbol l 0 R
    ContDiff ℝ ∞ D ∧ ∀ n p, ‖iteratedFDeriv ℝ n D p‖ ≤
      (1+‖p.1‖)^(k+1) * T' n * (1+‖p.2‖)^(m' n) := by
  let C : ℝ := max 1 c⁻¹
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨fun n => m n + (k + 1), fun n => C^(m n) * T n,
    fun n => mul_nonneg (pow_nonneg hC₀ _) (hT n), ?_⟩
  intro l hl R hR D
  obtain ⟨hSmooth, hNear, hFar⟩ := hR
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hInv₀ : 0 ≤ l⁻¹ := inv_nonneg.mpr hl₀.le
  have hInv₁ : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have hD : ContDiff ℝ ∞ D :=
    (hSmooth.comp (contDiff_id.const_smul l⁻¹)).const_smul (l^0)
  refine ⟨hD, fun n p => ?_⟩
  have hDeriv : ‖iteratedFDeriv ℝ n D p‖ ≤ ‖iteratedFDeriv ℝ n R (l⁻¹ • p)‖ := by
    change ‖iteratedFDeriv ℝ n (pilotGrazingScaledSymbol l 0 R) p‖ ≤ _
    rw [pilotGrazingScaledSymbol_iteratedFDeriv l 0 n R hSmooth, pow_zero, one_mul, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hInv₀ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hInv₀ hInv₁)
  let a : ℝ := 1 + ‖p.1‖
  let b : ℝ := 1 + ‖p.2‖
  have ha : 1 ≤ a := le_add_of_nonneg_right (norm_nonneg _)
  have hb : 1 ≤ b := le_add_of_nonneg_right (norm_nonneg _)
  change ‖iteratedFDeriv ℝ n D p‖ ≤ a^(k+1) * (C^(m n) * T n) * b^(m n + (k+1))
  rcases le_total ‖(l⁻¹ • p).2‖ c with hp | hp
  · have hFactor : 1 ≤ a^(k+1) * C^(m n) * b^(m n + (k+1)) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hC)) (one_le_pow₀ hb)
    calc
      _ ≤ T n := hDeriv.trans (hNear n _ hp)
      _ ≤ (a^(k+1) * C^(m n) * b^(m n + (k+1))) * T n :=
        le_mul_of_one_le_left (hT n) hFactor
      _ = _ := by ring
  · have hRadius : ‖l⁻¹ • p‖ ≤ ‖p‖ := by
      rw [norm_smul, Real.norm_of_nonneg hInv₀]
      exact mul_le_of_le_one_left (norm_nonneg _) hInv₁
    have hProduct : 1 + ‖p‖ ≤ a * b := by
      dsimp only [a, b]
      rw [Prod.norm_def]
      have hMax : max ‖p.1‖ ‖p.2‖ ≤ ‖p.1‖ + ‖p.2‖ :=
        max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      nlinarith only [hMax, mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)]
    have hWeight : (1 + ‖l⁻¹ • p‖)^(k+1) ≤ a^(k+1) * b^(k+1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) ((add_le_add_right hRadius 1).trans hProduct) _
    have hMomentum : c ≤ ‖p.2‖ / l := by
      change c ≤ ‖l⁻¹ • p.2‖ at hp
      simpa only [norm_smul, Real.norm_of_nonneg hInv₀, div_eq_mul_inv, mul_comm] using hp
    have hScale : l ≤ C * b := by
      have hDiv : l ≤ ‖p.2‖ / c := by
        apply (le_div_iff₀ hc).2
        rw [mul_comm l c]
        exact (le_div_iff₀ hl₀).1 hMomentum
      refine hDiv.trans ?_
      rw [div_eq_mul_inv, mul_comm ‖p.2‖]
      exact mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left zero_le_one) (norm_nonneg _) hC₀
    have hScalePow : l^(m n) ≤ C^(m n) * b^(m n) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hl₀.le hScale _
    calc
      _ ≤ l^(m n) * T n * (1 + ‖l⁻¹ • p‖)^(k+1) := by
        simpa only [Nat.zero_add] using hDeriv.trans (hFar n _ hp)
      _ ≤ (C^(m n) * b^(m n)) * T n * (a^(k+1) * b^(k+1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hScalePow (hT n)) hWeight (by positivity)
          (mul_nonneg (mul_nonneg (pow_nonneg hC₀ _) (pow_nonneg (zero_le_one.trans hb) _)) (hT n))
      _ = _ := by rw [pow_add]; ring

end QG.Scalar.Measurements.Stations
