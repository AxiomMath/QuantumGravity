import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesPropagation

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations Filter MeasureTheory
open scoped ContDiff SchwartzMap

set_option autoImplicit false

local notation "Phase" => Space3 × Space3

open private faceFlatComplexFourier_eq_grazing from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier
open private grazingSymbol_weightedConstant grazingSymbol_weightedConstant_nonneg
  grazingSymbol_weighted_deriv from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolBound

theorem flight_frame_zero_jet (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    {c : ℝ} (hc : 0 < c) (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ K ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (g : 𝓢(Space3, ℂ)),
    (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q g ≤ S q) →
    ∀ F, PilotGrazingSymbolBounds l c 0 0 m T F → ∀ X : Space3,
      let R := fun z : Space3 => F (l⁻¹ • (X,z))
      let A := faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier g)) (-X)
      R.HasTemperateGrowth ∧ (1+‖X‖)^3 * ‖A - F 0 * g X‖ ≤ K * l⁻¹ ∧
        (1+‖X‖)^3 * ‖A‖ ≤ K := by
  obtain ⟨B, hB, hBound⟩ := pilotGrazingScaledSymbol_bound S hS 0 0 3 (by decide) hc m T hT
  let C := grazingSymbol_weightedConstant S 3 0
  have hC : 0 ≤ C := grazingSymbol_weightedConstant_nonneg S hS 3 0
  have hTC : 0 ≤ T 0 * C := mul_nonneg (hT 0) hC
  let K := 1 + (B + T 0 * C)
  have hBK : B + T 0 * C ≤ K := le_add_of_nonneg_left zero_le_one
  refine ⟨K, le_add_of_nonneg_right (add_nonneg hB hTC), ?_⟩
  intro l hl g hg F hF X R A
  let D : Space3 → ℂ := fun _ => F 0
  let E := R - D
  have hD : D.HasTemperateGrowth := Function.HasTemperateGrowth.const _
  have hZero (z : Space3) :
      pilotGrazingTaylor (pilotGrazingScaledSymbol l 0 F) (0 + 0) (X,z) = F 0 := by
    simp [pilotGrazingTaylor, pilotGrazingScaledSymbol]
  have hE : (fun z : Space3 => pilotGrazingScaledSymbol l 0 F (X,z) -
      pilotGrazingTaylor (pilotGrazingScaledSymbol l 0 F) (0 + 0) (X,z)) = E := by
    funext z
    simp only [hZero, E, Pi.sub_apply, R, D, pilotGrazingScaledSymbol, pow_zero, one_smul]
  have hResidual := hBound hl g hg F hF.1 hF.2.1 hF.2.2 X
  dsimp only at hResidual
  simp only [hE, Nat.zero_add, pow_one] at hResidual
  have hRsum : R = E + D := by
    funext z
    exact (sub_add_cancel (R z) (D z)).symm
  have hR : R.HasTemperateGrowth := hRsum ▸ hResidual.1.add hD
  have hMap (f₁ f₂ : 𝓢(Space3, ℂ)) :
      faceFlatComplexFourier (f₁ + F 0 • f₂) =
        faceFlatComplexFourier f₁ + F 0 • faceFlatComplexFourier f₂ := by
    simp only [faceFlatComplexFourier_eq_grazing, map_add, map_smul]
  have hSplit : A = faceFlatComplexFourier
      (SchwartzMap.smulLeftCLM ℂ E (faceFlatComplexFourier g)) (-X) + F 0 * g X := by
    dsimp only [A]
    rw [hRsum, SchwartzMap.smulLeftCLM_add hResidual.1 hD]
    simp only [D, SchwartzMap.smulLeftCLM_const, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, hMap, smul_eq_mul, pilotGrazingFourier_inversion]
  have hError : (1 + ‖X‖)^3 * ‖A - F 0 * g X‖ ≤ B * l⁻¹ := by
    rw [hSplit, add_sub_cancel_right]
    exact hResidual.2
  have hF₀ : ‖F 0‖ ≤ T 0 := by
    simpa only [norm_iteratedFDeriv_zero] using hF.2.1 0 (0 : Phase) (by simpa using hc.le)
  have hgDecay : (1 + ‖X‖)^3 * ‖g X‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero, mul_one] using
      grazingSymbol_weighted_deriv S hS (δ := 1) zero_le_one g
        (fun q => by simpa only [mul_one] using hg q) 3 0 X
  have hMain : (1 + ‖X‖)^3 * ‖F 0 * g X‖ ≤ T 0 * C := by
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul hF₀ hgDecay (by positivity) (hT 0)
  have hInv₀ : 0 ≤ l⁻¹ := inv_nonneg.mpr (zero_le_one.trans hl)
  have hInv₁ : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  refine ⟨hR, hError.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right hTC).trans hBK) hInv₀), ?_⟩
  have hTri : ‖A‖ ≤ ‖A - F 0 * g X‖ + ‖F 0 * g X‖ := by
    simpa only [sub_add_cancel] using norm_add_le (A - F 0 * g X) (F 0 * g X)
  calc
    _ ≤ (1 + ‖X‖)^3 * (‖A - F 0 * g X‖ + ‖F 0 * g X‖) :=
      mul_le_mul_of_nonneg_left hTri (by positivity)
    _ ≤ B * l⁻¹ + T 0 * C := by
      rw [mul_add]
      exact add_le_add hError hMain
    _ ≤ B + T 0 * C := add_le_add_left (mul_le_of_le_one_right hB hInv₁) _
    _ ≤ K := hBK

end QG.Scalar.Fields
