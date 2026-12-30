import QG.Scalar.Fields.Newton.Activation.NewtonSandwichPrice
import QG.Scalar.Fields.Transfers.MovingOrderedWaitSoft

/-! Scalar approximation of a soft copy and the signed two-copy column. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel
open private movingOrderedWait_cut_norm from QG.Scalar.Fields.Transfers.MovingOrderedWaitSoft

set_option autoImplicit false

/-- The exact scalar expression obtained by replacing the five inputs of
the soft copy by their values on the column. -/
def newtonCopyValue (bias gamma beta m w a e₀ eν : ℝ) : ℝ :=
  m - gamma * ((1 - w) ^ 2 * m) + w ^ 2 * (bias * m - beta * e₀ - a ^ 2 * eν)

/-- A common bound controls the operator norm and the column approximation
for each copy. Only the exterior scalar factors need their own bounds. -/
theorem newton_copy_column {H : Hilbert} {B : ℝ} (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ {bias gamma beta m w a e₀ eν δ : ℝ} {u : H.E}
      {M W A E₀ Eν : Op H},
      |bias| ≤ B → |gamma| ≤ B → |beta| ≤ B → ‖M‖ ≤ B → ‖E₀‖ ≤ B → ‖Eν‖ ≤ B →
      ‖W‖ ≤ 1 → ‖1 - W‖ ≤ 1 → ‖A‖ ≤ 1 → w ∈ Set.Icc (0 : ℝ) 1 → |a| ≤ 1 →
      ‖M u - m • u‖ ≤ δ → ‖W u - w • u‖ ≤ δ → ‖A u - a • u‖ ≤ δ →
      ‖E₀ u - e₀ • u‖ ≤ δ → ‖Eν u - eν • u‖ ≤ δ →
      ‖movingOrderedWait_softCopy bias gamma beta M W A E₀ Eν‖ ≤ C ∧
        ‖movingOrderedWait_softCopy bias gamma beta M W A E₀ Eν u -
          newtonCopyValue bias gamma beta m w a e₀ eν • u‖ ≤ C * δ := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  let C := 6 * B ^ 2 + 17 * B + 10
  refine ⟨C, by dsimp [C]; nlinarith only [hB₀, sq_nonneg B], ?_⟩
  intro bias gamma beta m w a e₀ eν δ u M W A E₀ Eν
    hBias hGamma hBeta hM hE₀ hEν hW hW' hA hw ha hm hwu hau he₀ heν
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hm
  have hwb : |w| ≤ 1 := by simpa only [abs_of_nonneg hw.1] using hw.2
  have hw' : |1 - w| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hw.2)]
    exact sub_le_self _ hw.1
  have hComplement : ‖(1 - W) u - (1 - w) • u‖ ≤ δ := by
    have heq : (1 - W) u - (1 - w) • u = -(W u - w • u) := by
      simp only [sub_apply, one_apply_eq_self, sub_smul, one_smul]
      abel
    rwa [heq, norm_neg]
  have hCut := newton_sandwich_price zero_le_one hB₀ hW' hw' hM hComplement hm
  have hSmall := newton_sandwich_price zero_le_one hB₀ hA ha hEν hau heν
  let R := bias • M - beta • E₀ - A * Eν * A
  let ρ := bias * m - beta * e₀ - a ^ 2 * eν
  have hR : ‖R‖ ≤ 2 * B ^ 2 + B := calc
    _ ≤ (‖bias • M‖ + ‖beta • E₀‖) + ‖A * Eν * A‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (B * B + B * B) + B := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (add_le_add (mul_le_mul hBias hM (norm_nonneg _) hB₀)
        (mul_le_mul hBeta hE₀ (norm_nonneg _) hB₀)) ((movingOrderedWait_cut_norm hA).trans hEν)
    _ = _ := by ring
  have hBiasCol : ‖bias • (M u - m • u)‖ ≤ B * δ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hBias hm (norm_nonneg _) hB₀
  have hBetaCol : ‖beta • (E₀ u - e₀ • u)‖ ≤ B * δ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hBeta he₀ (norm_nonneg _) hB₀
  have hRCol : ‖R u - ρ • u‖ ≤ (4 * B + 3) * δ := by
    have hEq : R u - ρ • u = bias • (M u - m • u) - beta • (E₀ u - e₀ • u) -
        ((A * Eν * A) u - (a ^ 2 * eν) • u) := by
      simp only [R, ρ, sub_apply, smul_apply, smul_sub, sub_smul, mul_smul]
      abel
    rw [hEq]
    exact ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add hBiasCol hBetaCol)) hSmall)).trans_eq
        (by ring)
  have hOuter := newton_sandwich_price zero_le_one (by positivity : 0 ≤ 2 * B ^ 2 + B)
    hW hwb hR hwu hRCol
  have hGammaCol :
      ‖gamma • (((1 - W) * M * (1 - W)) u - ((1 - w) ^ 2 * m) • u)‖ ≤
        B * (2 * 1 * B * δ + 3 * 1 ^ 2 * δ) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hGamma hCut (norm_nonneg _) hB₀
  constructor
  · calc
      _ ≤ (1 + |bias| + |gamma|) * ‖M‖ + |beta| * ‖E₀‖ + ‖Eν‖ :=
        movingOrderedWait_softCopy_norm bias gamma beta hW hW' hA
      _ ≤ (1 + B + B) * B + B * B + B := by gcongr
      _ ≤ C := by dsimp [C]; nlinarith only [hB₀, sq_nonneg B]
  · have hSplit :
        movingOrderedWait_softCopy bias gamma beta M W A E₀ Eν u -
            newtonCopyValue bias gamma beta m w a e₀ eν • u =
          (M u - m • u) - gamma • (((1 - W) * M * (1 - W)) u - ((1 - w) ^ 2 * m) • u) +
            ((W * R * W) u - (w ^ 2 * ρ) • u) := by
      simp only [movingOrderedWait_softCopy, newtonCopyValue, R, ρ, sub_apply, add_apply,
        smul_apply, smul_sub, sub_smul, add_smul, mul_smul]
      abel
    rw [hSplit]
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add hm hGammaCol)) hOuter)).trans_eq
        (by dsimp [C]; ring)

/-- The selected exterior sine sandwiches the difference of the two
copies on the same column. Its error is charged against their norms. -/
theorem newton_soft_column {H : Hilbert} {C : ℝ} (hC : 1 ≤ C)
    {J T₁ T₂ : Op H} {j t₁ t₂ δ : ℝ} {u : H.E}
    (hJ : ‖J‖ ≤ 1) (hj : |j| ≤ 1) (hT₁ : ‖T₁‖ ≤ C) (hT₂ : ‖T₂‖ ≤ C)
    (hju : ‖J u - j • u‖ ≤ δ)
    (ht₁ : ‖T₁ u - t₁ • u‖ ≤ C * δ) (ht₂ : ‖T₂ u - t₂ • u‖ ≤ C * δ) :
    ‖movingOrderedWait_soft J T₁ T₂ u - (t₁ + (1 / 7 : ℝ) * j ^ 2 * (t₁ - t₂)) • u‖ ≤
      5 * C * δ := by
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hju
  have hDiff : ‖T₁ - T₂‖ ≤ 2 * C :=
    ((norm_sub_le _ _).trans (add_le_add hT₁ hT₂)).trans_eq (by ring)
  have hDiffCol : ‖(T₁ - T₂) u - (t₁ - t₂) • u‖ ≤ 2 * C * δ := by
    have hEq : (T₁ - T₂) u - (t₁ - t₂) • u = (T₁ u - t₁ • u) - (T₂ u - t₂ • u) := by
      simp only [sub_apply, sub_smul]
      abel
    rw [hEq]
    exact ((norm_sub_le _ _).trans (add_le_add ht₁ ht₂)).trans_eq (by ring)
  have hSandwich := newton_sandwich_price zero_le_one (by positivity : 0 ≤ 2 * C)
    hJ hj hDiff hju hDiffCol
  have hSplit :
      movingOrderedWait_soft J T₁ T₂ u - (t₁ + (1 / 7 : ℝ) * j ^ 2 * (t₁ - t₂)) • u =
        (T₁ u - t₁ • u) + (1 / 7 : ℝ) • ((J * (T₁ - T₂) * J) u - (j ^ 2 * (t₁ - t₂)) • u) := by
    simp only [movingOrderedWait_soft, add_apply, smul_apply, add_smul, mul_smul, smul_sub]
    abel
  have hWeighted :
      ‖(1 / 7 : ℝ) • ((J * (T₁ - T₂) * J) u - (j ^ 2 * (t₁ - t₂)) • u)‖ ≤
        (1 / 7 : ℝ) * (10 * C * δ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 7 : ℝ))]
    exact mul_le_mul_of_nonneg_left (hSandwich.trans_eq (by ring)) (by norm_num)
  rw [hSplit]
  exact ((norm_add_le _ _).trans (add_le_add ht₁ hWeighted)).trans
    (by nlinarith only [mul_nonneg hC₀ hδ])

end QG.Scalar.Fields
