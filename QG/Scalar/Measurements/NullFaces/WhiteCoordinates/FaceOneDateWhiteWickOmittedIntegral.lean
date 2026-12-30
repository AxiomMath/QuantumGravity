import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCauchyPair

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

open private exterior_rpow from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterLocalization

/-- Envelope for the position in the exterior, with positive inner radius. -/
private def wickExteriorEnvelope (b : ℝ) (n : ℕ) (x : Space3) : ℝ :=
  if b/2 < ‖x‖ then ‖x‖ ^ (-(n : ℝ)) else 0

/-- Integrable envelope for the other position, including the center. -/
private def wickGlobalEnvelope (m : ℕ) (x : Space3) : ℝ :=
  (max 1 ‖x‖) ^ (-(m : ℝ))

private theorem wickExteriorEnvelope_integrable {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 < n) :
    Integrable (wickExteriorEnvelope b n) volume := by
  have hSet : MeasurableSet {x : Space3 | b/2 < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hInt := (exterior_rpow (a := b/2) (p := -(n : ℝ)) (by positivity)
    (neg_lt_neg (by exact_mod_cast hn : (3 : ℝ) < (n : ℝ)))).1.integrable_indicator hSet
  have he : wickExteriorEnvelope b n = {x : Space3 | b/2 < ‖x‖}.indicator
      (fun x => ‖x‖ ^ (-(n : ℝ))) := rfl
  rwa [he]

private theorem wickGlobalEnvelope_integrable {m : ℕ} (hm : 3 < m) :
    Integrable (wickGlobalEnvelope m) volume := by
  have hMeas : Measurable (wickGlobalEnvelope m) := by unfold wickGlobalEnvelope; fun_prop
  have hBall : IntegrableOn (wickGlobalEnvelope m) (Metric.closedBall 0 1) volume := by
    refine (integrableOn_const (C := (1:ℝ))
      (isCompact_closedBall (0 : Space3) 1).measure_ne_top).mono' hMeas.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    unfold wickGlobalEnvelope
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hExt : IntegrableOn (wickGlobalEnvelope m) (Metric.closedBall 0 1)ᶜ volume := by
    have he : (Metric.closedBall (0 : Space3) 1)ᶜ = {x : Space3 | 1 < ‖x‖} := by
      ext x
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_ofPred_eq]
    rw [he]
    refine (exterior_rpow (a := 1) (p := -(m : ℝ)) one_pos
      (neg_lt_neg (by exact_mod_cast hm : (3 : ℝ) < (m : ℝ)))).1.congr_fun ?_ (measurableSet_lt measurable_const measurable_norm)
    intro x hx
    change 1 < ‖x‖ at hx
    simp [wickGlobalEnvelope, max_eq_right hx.le]
  simpa only [union_compl_self, integrableOn_univ] using hBall.union hExt

/-- Joint L¹ price of a derivative of the omitted two-position potential.
The pointwise premises are the respective exterior estimates. The factor
ℓ⁶ is the exact Lebesgue change of variables on the two positions. -/
theorem whiteWickOmittedPair_fderiv_integrable {b : ℝ} (hb : 0 < b)
    {n m : ℕ} (hn : 3 < n) (hm : 3 < m) :
    ∃ C ≥ 0, ∀ {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : ℓ*b < R)
      (U : Plane → ℂ), ContDiff ℝ ∞ U → ∀ (j : ℕ) {B : ℝ}, 0 ≤ B →
        let f := whiteWickOmittedPair (oneDateCauchyMask (mul_pos hℓ hb) hR) U
        (∀ x : Plane, ℓ*b ≤ ‖x.1‖ →
          ‖iteratedFDeriv ℝ j f x‖ ≤
            B * (‖x.1‖/ℓ)^(-(n : ℝ)) * (max 1 (‖x.2‖/ℓ))^(-(m : ℝ))) →
        (∀ x : Plane, ℓ*b ≤ ‖x.2‖ →
          ‖iteratedFDeriv ℝ j f x‖ ≤
            B * (‖x.2‖/ℓ)^(-(n : ℝ)) * (max 1 (‖x.1‖/ℓ))^(-(m : ℝ))) →
        Integrable (iteratedFDeriv ℝ j f) whiteWickPlaneVolume ∧
          (∫ x : Plane, ‖iteratedFDeriv ℝ j f x‖ ∂whiteWickPlaneVolume) ≤ C * ℓ^6 * B := by
  let E := wickExteriorEnvelope b n
  let H := wickGlobalEnvelope m
  let C := 2 * (∫ x, E x) * (∫ x, H x)
  have hE : Integrable E volume := wickExteriorEnvelope_integrable hb hn
  have hH : Integrable H volume := wickGlobalEnvelope_integrable hm
  have hE₀ (x : Space3) : 0 ≤ E x := by dsimp [E, wickExteriorEnvelope]; split <;> positivity
  have hH₀ (x : Space3) : 0 ≤ H x := Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (integral_nonneg hE₀)) (integral_nonneg hH₀)
  refine ⟨C, hC, ?_⟩
  intro ℓ R hℓ hR U hU j B hB f h₁ h₂
  let A := fun x : Space3 => E (ℓ⁻¹ • x)
  let D := fun x : Space3 => H (ℓ⁻¹ • x)
  have hA : Integrable A := hE.comp_smul (inv_ne_zero hℓ.ne')
  have hD : Integrable D := hH.comp_smul (inv_ne_zero hℓ.ne')
  have hScale (x : Space3) : ‖ℓ⁻¹ • x‖ = ‖x‖/ℓ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le), div_eq_inv_mul]
  have hExterior (x : Space3) (hx : ℓ*b ≤ ‖x‖) : A x = (‖x‖/ℓ)^(-(n : ℝ)) := by
    have hi : b ≤ ‖x‖/ℓ := (le_div_iff₀ hℓ).mpr (by simpa only [mul_comm] using hx)
    simp only [A, E, wickExteriorEnvelope, hScale, ite_eq_left ((by linarith : b/2 < b).trans_le hi)]
  have hGlobal (x : Space3) : D x = (max 1 (‖x‖/ℓ))^(-(m : ℝ)) := by
    simp only [D, H, wickGlobalEnvelope, hScale]
  let J := fun x : Plane => B * (A x.1 * D x.2 + D x.1 * A x.2)
  have hJ : Integrable J whiteWickPlaneVolume :=
    ((hA.mul_prod hD).add (hD.mul_prod hA)).const_mul B
  have hNon (x : Plane) : 0 ≤ J x := mul_nonneg hB
    (add_nonneg (mul_nonneg (hE₀ _) (hH₀ _)) (mul_nonneg (hH₀ _) (hE₀ _)))
  have hMajor (x : Plane) : ‖iteratedFDeriv ℝ j f x‖ ≤ J x := by
    by_cases hx : ℓ*b ≤ ‖x.1‖
    · have he := h₁ x hx
      rw [← hExterior x.1 hx, ← hGlobal x.2, mul_assoc] at he
      exact he.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg (hH₀ _) (hE₀ _))) hB)
    · by_cases hy : ℓ*b ≤ ‖x.2‖
      · have he := h₂ x hy
        rw [← hExterior x.2 hy, ← hGlobal x.1, mul_assoc, mul_comm (A x.2)] at he
        exact he.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (mul_nonneg (hE₀ _) (hH₀ _))) hB)
      · rw [whiteWickOmittedPair_fderiv_zero (mul_pos hℓ hb) hR U j (lt_of_not_ge hx) (lt_of_not_ge hy),
          norm_zero]
        exact hNon x
  have hf : ContDiff ℝ ∞ f := whiteWickOmittedPair_contDiff _ hU
  have hF : Integrable (iteratedFDeriv ℝ j f) whiteWickPlaneVolume :=
    hJ.mono' (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable (ae_of_all _ hMajor)
  have hIntegral (v : Space3 → ℝ) :
      (∫ x, v (ℓ⁻¹ • x)) = ℓ^3 * ∫ x, v x := by
    rw [Measure.integral_comp_smul_of_nonneg volume v _ (hR := inv_nonneg.mpr hℓ.le)]
    simp only [show Module.finrank ℝ Space3 = 3 by simp [Space3], inv_pow, inv_inv, smul_eq_mul]
  refine ⟨hF, (integral_mono hF.norm hJ hMajor).trans_eq ?_⟩
  unfold J C A D whiteWickPlaneVolume
  rw [integral_const_mul, integral_add (hA.mul_prod hD) (hD.mul_prod hA), integral_prod_mul,
    integral_prod_mul, hIntegral E, hIntegral H]
  ring

end QG.Scalar.Laboratory
