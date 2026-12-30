import QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Integration.Calibration.CutWeylDriftBudget
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnKernel

/-! Uniform ordinary amplitude of the fitted terminal label. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredQuiet
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)
open private frequency_toAmp_weight from QG.Scalar.Fields.Operators.Frequency
open private correction_inner from QG.Scalar.Fields.Operators.Centres
open private newton_drift_eq_correction from QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_configuration from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem turn_incident_poly (c : Constants) {Y : Amp} (hY : X 6 Y)
    (hf : Amplitude (toAmp c Y)) :
    let N := normAmp (weightAmp (poly 2) (toAmp c Y))
    Amplitude (weightAmp (poly 2) (toAmp c Y)) ∧
      N ≤ normAmp (toAmp c Y) + (3 / Real.sqrt c.hbar) * xNorm 6 Y := by
  let H := (Real.sqrt c.hbar)⁻¹
  let w (k : Space3) := H * ((2 + ‖k‖) * Real.sqrt ‖k‖)
  have hH : 0 ≤ H := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hc (k : Space3) : ‖k‖ * (Real.sqrt (c.hbar * ‖k‖))⁻¹ = H * Real.sqrt ‖k‖ := by
    apply mul_left_cancel₀ hl.ne'
    have he := frequency_toAmp_weight c k
    unfold ScalarModel.BH.frequency at he
    rw [div_eq_mul_inv] at he
    dsimp only [H]
    linear_combination he
  have hEq : weightAmp (poly 2) (toAmp c Y) = toAmp c Y + weightAmp w Y := by
    have hFactor (k : Space3) : poly 2 k * (Real.sqrt (c.hbar * ‖k‖))⁻¹ =
        (Real.sqrt (c.hbar * ‖k‖))⁻¹ + w k := by
      unfold poly w
      calc
        _ = (Real.sqrt (c.hbar * ‖k‖))⁻¹ +
            (2 + ‖k‖) * (‖k‖ * (Real.sqrt (c.hbar * ‖k‖))⁻¹) := by ring
        _ = _ := by rw [hc]; ring
    funext k i
    simp only [weightAmp, toAmp, w, weightedAmp, Pi.smul_apply, Pi.add_apply,
      Complex.real_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, hFactor,
      Complex.ofReal_add, add_mul]
  have hw : Amplitude (weightAmp w Y) ∧ normAmp (weightAmp w Y) ≤ (3*H) * xNorm 6 Y := by
    refine weightAmp_budget (amplitude_norm_of_order hY).1 (by unfold w; fun_prop) hY
      (mul_nonneg (by norm_num) hH) fun k => ?_
    have hOne : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hNorm : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    have hRoot : Real.sqrt ‖k‖ ≤ bracket k :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (‖k‖ - 1/2)])
    rw [abs_of_nonneg (show 0 ≤ w k from mul_nonneg hH (by positivity)),
      abs_of_nonneg (pow_nonneg (zero_le_one.trans hOne) _)]
    calc
      w k ≤ H * ((3 * bracket k) * bracket k) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (by linarith only [hOne,hNorm]) hRoot (Real.sqrt_nonneg _) (by positivity)) hH
      _ = (3*H) * bracket k ^ 2 := by ring
      _ ≤ (3*H) * bracket k ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOne (by decide)) (by positivity)
  dsimp only
  rw [hEq]
  exact ⟨amplitude_add hf hw.1, (normAmp_add_bound hf hw.1).trans
    (add_le_add le_rfl (by simpa only [H, div_eq_mul_inv] using hw.2))⟩

/-- Bounded order-six energy data and a bounded ordinary incident amplitude
give a uniform ordinary norm for the exact fitted center at every positive scale. -/
theorem newton_turn_amplitude {c : Constants} (A : Shear c) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B ≥ (0 : ℝ), ∀ {Y : Amp}, X 6 Y → Amplitude (toAmp c Y) →
      xNorm 6 Y ≤ R → normAmp (toAmp c Y) ≤ R → ∀ {L : ℝ} (hL : 0 < L),
        normAmp (responseLargeKickCenterLabel A hL (toAmp c Y)) ≤ B := by
  obtain ⟨D,hD,hKernel⟩ := newton_turn_kernel A
  let M := R + (3 / Real.sqrt c.hbar) * R
  let P := (3 / c.hbar) * (D * M^2)
  have hCoeff : 0 ≤ 3 / c.hbar := div_nonneg (by norm_num) c.quantum.le
  have hScale : 0 ≤ 3 / Real.sqrt c.hbar := by positivity
  have hP : 0 ≤ P := mul_nonneg hCoeff (mul_nonneg hD (sq_nonneg _))
  refine ⟨R + P, add_nonneg hR hP, ?_⟩
  intro Y hY hf hYr hfr L hL
  let f := toAmp c Y
  obtain ⟨hfw,hN⟩ := turn_incident_poly c hY hf
  have hN' : normAmp (weightAmp (poly 2) f) ≤ M :=
    hN.trans (add_le_add hfr (mul_le_mul_of_nonneg_left hYr hScale))
  let U := dilationFrame hL
  let u := shift (dilate L f)
  let w := (A.form u).drift (-1 / c.hbar)
  let q := U.symm w
  have hTest (v : realFrameSpace) : |⟪q,v⟫_ℝ| ≤ (P/L) * ‖v‖ := by
    have hInner : ⟪q,v⟫_ℝ = (3/c.hbar) * A.A u u (U v) := by
      calc
        _ = ⟪w,U v⟫_ℝ := by
          rw [← show U q = w from U.apply_symm_apply w]
          exact (U.inner_map_map q v).symm
        _ = _ := by
          dsimp only [w, u]
          rw [newton_drift_eq_correction, correction_inner]
    have hBound := hKernel hL hf hfw v
    change |A.A u u (U v)| ≤ D / L * normAmp (weightAmp (poly 2) f)^2 * ‖v‖ at hBound
    rw [hInner, abs_mul, abs_of_nonneg hCoeff]
    have hPaid : D / L * normAmp (weightAmp (poly 2) f)^2 * ‖v‖ ≤ D / L * M^2 * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hN' 2)
          (div_nonneg hD hL.le)) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left (hBound.trans hPaid) hCoeff).trans_eq (by dsimp only [P]; ring)
  have hq : ‖q‖ ≤ P/L := by
    rcases (norm_nonneg q).eq_or_lt with hz | hz
    · rw [← hz]
      exact div_nonneg hP hL.le
    · have ht := hTest q
      rw [real_inner_self_eq_norm_mul_norm, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at ht
      exact (mul_le_mul_iff_left₀ hz).mp (by simpa only [mul_comm] using ht)
  have hDrift : (A.form (shift (dilate L (L • f)))).drift (-1 / c.hbar) = L^2 • w := by
    rw [show L • f = (L : ℂ) • f by rfl, dilate_smul_amp]
    exact A.wick_drift_smul (dilate_valid hL hf) L _
  have hCenter : responseLargeKickCenterLabel A hL f =
      f + L⁻¹ • configuration (L^2 • q) := by
    unfold responseLargeKickCenterLabel
    rw [hDrift, map_smul]
    change f + (L : ℂ)⁻¹ • configuration (L^2 • q) =
      f + ((L⁻¹ : ℝ) : ℂ) • configuration (L^2 • q)
    rw [Complex.ofReal_inv]
  have hErr : normAmp (L⁻¹ • configuration (L^2 • q)) ≤ P := by
    rw [normAmp_real_smul _ (config_valid _), abs_of_nonneg (inv_nonneg.mpr hL.le),
      normAmp_configuration, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ L⁻¹ * (L^2 * (P/L)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) (inv_nonneg.mpr hL.le)
      _ = P := by field_simp
  rw [hCenter]
  exact (normAmp_add_bound hf (line_valid (config_valid _) L⁻¹)).trans (add_le_add hfr hErr)

end QG.Scalar.Laboratory
