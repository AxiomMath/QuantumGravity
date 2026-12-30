import QG.Scalar.Measurements.Area.Modular.AreaWickFibreBound
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPairDilation

/-! Scaling the literal cut fibre with one ordinary half-energy on the output. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Laboratory

private theorem areaWickFibreLog_square {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p) :
    areaWickFibreLog (p / L)^2 ≤
      9 * (1 + Real.log L) * (max 1 p⁻¹) ^ (1/5 : ℝ) := by
  have hL₀ := zero_lt_one.trans_le hL
  let A := max 1 p⁻¹
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ := zero_lt_one.trans_le hA
  have hAp : p⁻¹ ≤ A := le_max_right _ _
  have hLA : 1 ≤ L * A := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hA)]
  have hProd : 2 + 2 / (p / L) ≤ 4 * L * A := by
    rw [div_div_eq_mul_div, div_eq_mul_inv]
    have h := mul_le_mul_of_nonneg_left hAp (show 0 ≤ 2 * L by positivity)
    linarith
  have hLog := Real.log_le_log (show 0 < 2 + 2 / (p / L) by positivity) hProd
  rw [Real.log_mul (by positivity : 4 * L ≠ 0) hA₀.ne', Real.log_mul (by norm_num) hL₀.ne'] at hLog
  have hFour : Real.log 4 ≤ 3 := by
    simpa only [show (4 : ℝ) - 1 = 3 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ))
  have hSmall := Real.log_le_rpow_div hA₀.le (by norm_num : (0 : ℝ) < 1/5)
  have hAexp : 1 ≤ A ^ (1/5 : ℝ) := Real.one_le_rpow hA (by norm_num)
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have hRight : 1 ≤ 9 * (1 + Real.log L) * A ^ (1/5 : ℝ) := by
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hAexp)]
  unfold areaWickFibreLog
  by_cases h : Real.sqrt (Real.log (2 + 2 / (p / L))) ≤ 1
  · rw [max_eq_left h, one_pow]
    exact hRight
  rw [max_eq_right (le_of_not_ge h), Real.sq_sqrt (by
    apply Real.log_nonneg
    have : 0 ≤ 2 / (p / L) := by positivity
    linarith)]
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hAexp)]

private theorem areaWick_scaledBudget {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p) :
    let D := areaWickFibreLog (p / L)
    (1 + 2 * p * D) * (p / L)^2 * D^8 ≤
      2 * 9^5 * (1 + Real.log L)^5 * (1 + p)^3 / L^2 := by
  dsimp only
  let D := areaWickFibreLog (p / L)
  let A := max 1 p⁻¹
  let Λ := 1 + Real.log L
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; linarith [Real.log_nonneg hL]
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ := zero_le_one.trans hD
  have hA : 1 ≤ A := le_max_left _ _
  have hPow : D^10 ≤ 9^5 * Λ^5 * A := by
    have h := pow_le_pow_left₀ (sq_nonneg D) (areaWickFibreLog_square hL hp) 5
    have hAeq : (A ^ (1/5 : ℝ))^5 = A := by
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hA)]
      norm_num
    change (D^2)^5 ≤ (9 * Λ * A ^ (1/5 : ℝ))^5 at h
    rw [← pow_mul, mul_pow (9 * Λ), mul_pow 9, hAeq] at h
    exact h
  have hAD : p^2 * A ≤ (1+p)^2 := by
    change p^2 * max 1 p⁻¹ ≤ (1+p)^2
    rw [mul_max_of_nonneg _ _ (sq_nonneg p), max_le_iff]
    constructor
    · nlinarith [hp.le]
    · rw [pow_two, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
      nlinarith [sq_nonneg p]
  have hPrefactor : 1 + 2 * p * D ≤ 2 * (1+p) * D := by nlinarith only [hD]
  have hL₀ := zero_lt_one.trans_le hL
  calc
    _ ≤ (2 * (1+p) * D) * (p / L)^2 * D^8 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrefactor (sq_nonneg _)) (by positivity)
    _ = (2 * (1+p) * p^2 / L^2) * D^9 := by rw [div_pow]; ring
    _ ≤ (2 * (1+p) * p^2 / L^2) * D^10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by decide)) (by positivity)
    _ ≤ (2 * (1+p) * p^2 / L^2) * (9^5 * Λ^5 * A) :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = (2 * 9^5 * Λ^5 * (1+p) / L^2) * (p^2 * A) := by ring
    _ ≤ (2 * 9^5 * Λ^5 * (1+p) / L^2) * (1+p)^2 := by gcongr
    _ = _ := by ring

/-- The exact rescaled Wick symbol satisfies the squared half-energy fibre
estimate with an inverse-square length factor and a fixed logarithmic power. -/
theorem areaWick_scaled_halfEnergy_fibre (cut : ShearCut) {C : ℝ} (hC : 0 ≤ C)
    {K : Shell 3 → Spins 3 → ℂ} (hMeas : ∀ a, Measurable (fun k => K k a))
    (hK : ∀ k a, ‖K k a‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (hZero : ∀ k a, cut.weight k = 0 → K k a = 0)
    {L : ℝ} (hL : 1 ≤ L) (u : Space3) (a : Spins 3) (j : Fin 3) :
    let g (v : Space3) := (1 + ‖planeTriple (u,v) j‖) *
      ‖rareReturn_dilatedShell L (fun k => K k a) (planeTriple (u,v))‖^2
    Integrable g ∧ (∫ v, g v) ≤
        (24576 * Real.pi * C^2) * (2 * 9^5 * (1 + Real.log L)^5 * (1 + ‖u‖)^3 / L^2) := by
  dsimp only
  have hL₀ := zero_lt_one.trans_le hL
  let u' := L⁻¹ • u
  let F (v : Space3) := (1 + L * ‖planeTriple (u',v) j‖) * ‖K (planeTriple (u',v)) a‖^2
  let D := areaWickFibreLog ‖u'‖
  have hFn : ‖u'‖ = ‖u‖ / L := by
    rw [show u' = L⁻¹ • u from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le),
      div_eq_mul_inv, mul_comm]
  obtain ⟨hFi, hF⟩ := areaWick_halfEnergy_fibre_bound cut hC hMeas hK hZero u' a j hL₀.le
  change Integrable F at hFi
  change (∫ v, F v) ≤ (1 + L * (2 * ‖u'‖ * D)) * (24576 * Real.pi * C^2 * ‖u'‖^2 * D^8) at hF
  have hprod : ∀ v : Space3,
      (fun i => L⁻¹ • planeTriple (u,v) i) = planeTriple (u', L⁻¹ • v) := by
    intro v
    funext i
    fin_cases i <;> simp [planeTriple, u', smul_sub, smul_neg]
  have hpow : (L ^ (-3/2 : ℝ))^2 = (L^3)⁻¹ := by
    rw [← Real.rpow_mul_natCast hL₀.le]
    norm_num [Real.rpow_neg hL₀.le, Real.rpow_natCast]
  have he : (fun v : Space3 => (1 + ‖planeTriple (u,v) j‖) *
      ‖rareReturn_dilatedShell L (fun k => K k a) (planeTriple (u,v))‖^2) =
      fun v => (L^3)⁻¹ * F (L⁻¹ • v) := by
    funext v
    unfold F rareReturn_dilatedShell
    rw [← hprod v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le),
      mul_inv_cancel_left₀ hL₀.ne', norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _), mul_pow, hpow]
    ring
  rw [he]
  refine ⟨(hFi.comp_smul (inv_ne_zero hL₀.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume F hL₀.le,
    finrank_euclideanSpace_fin, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
  by_cases hp : 0 < ‖u‖
  · refine hF.trans ?_
    have hScale : L * (2 * ‖u'‖ * D) = 2 * ‖u‖ * D := by rw [hFn]; field_simp
    rw [hScale, hFn, show D = areaWickFibreLog (‖u‖ / L) by dsimp [D]; rw [hFn]]
    convert mul_le_mul_of_nonneg_left (areaWick_scaledBudget hL hp)
      (show 0 ≤ 24576 * Real.pi * C^2 by positivity [Real.pi_pos]) using 1
    ring
  · have hz : ‖u‖ = 0 := le_antisymm (not_lt.mp hp) (norm_nonneg _)
    rw [hFn, hz] at hF
    have hZeroF : (∫ v, F v) ≤ 0 := by simpa using hF
    exact hZeroF.trans (by positivity [Real.pi_pos, Real.log_nonneg hL])

end QG.Scalar.Laboratory
