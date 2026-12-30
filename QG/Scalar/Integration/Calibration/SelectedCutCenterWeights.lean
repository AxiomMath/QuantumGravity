import QG.Scalar.Integration.Calibration.SelectedCutScalarCenter
import QG.Scalar.Integration.Calibration.CompactCalibrationLabels
import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Fields.Returns.Laws.ScalarParity

/-! The selected ordinary center on the exact normalized annular labels. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson QG.Scalar.Fields
open Canonical.BH.Calibration QG.Scalar.Geometry.PriorGaussian
open private dilate_add_amp dilate_smul_amp dilate_congr_amp
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_strength from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private undilated_configuration_support weighted_configuration_band
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private response_annular_budget_bounds from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weighted_amp_smul normAmp_smul_eq bare_norm_le_weighted
  from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy

variable {c : Constants}

private theorem selectedCutCenter_eq_add_drift (E : Shear c)
    {L : ℝ} (hL : 0 < L) (f : Amp) :
    let g := dilate L (L • f)
    selectedCutCenter E L g = f +
      L⁻¹ • dilate L⁻¹ (configuration ((E.form (shift g)).drift (-1 / c.hbar))) := by
  intro g
  rw [selectedCutCenter, cutWeylOrdinaryLabel, dilate_add_amp, smul_add]
  change L⁻¹ • dilate L⁻¹ (dilate L (L • f)) + _ = _
  rw [show dilate L⁻¹ (dilate L (L • f)) = L • f by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (L • f),
    smul_smul, inv_mul_cancel₀ hL.ne', one_smul]

/-- The two coherent centers are the same in Fourier Lebesgue measure. -/
theorem selectedCutCenter_ae_responseLargeKickCenter (E : Shear c)
    {L : ℝ} (hL : 0 < L) (f : Amp) :
    selectedCutCenter E L (dilate L (L • f)) =ᵐ[volume]
      responseLargeKickCenterLabel E hL f := by
  let d := (E.form (shift (dilate L (L • f)))).drift (-1 / c.hbar)
  let D := dilationFrame hL
  have he := dilate_congr_amp (inv_pos.mpr hL) (dilationFrame_configuration hL (D.symm d))
  rw [show dilationFrame hL (D.symm d) = d from D.apply_symm_apply d,
    show dilate L⁻¹ (dilate L (configuration (D.symm d))) = configuration (D.symm d) by
      simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (configuration (D.symm d))] at he
  rw [selectedCutCenter_eq_add_drift E hL f]
  exact he.mono fun k hk => by
    change f k + ((L⁻¹ : ℝ) : ℂ) • dilate L⁻¹ (configuration d) k =
      f k + (L⁻¹ : ℂ) • configuration (D.symm d) k
    rw [hk, Complex.ofReal_inv]

private theorem selectedCut_shift_support {f : Amp} (hf : Amplitude f) {L δ M : ℝ}
    (hL : 0 < L) (hSupport : ∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) :
    ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) →
      frameRep (shift (dilate L (L • f))) k = 0 := by
  let g := dilate L (L • f)
  have hg : Amplitude g := dilate_valid hL (line_valid hf L)
  have hs : ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hSupport]
      with k hk hz
    have hZero : f (L • k) = 0 := by
      apply hk
      rw [norm_smul, Real.norm_of_nonneg hL.le]
      exact fun h => hz ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using h.1),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using h.2)⟩
    funext i
    simp [g, dilate, hZero]
  filter_upwards [shift_rep hg, hs,
    (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hs]
    with k hk h₁ h₂ hn
  rw [hk]
  have hNeg : g (-k) = 0 := h₂ (by simpa only [norm_neg] using hn)
  funext i
  by_cases hi : i = sc <;>
    simp [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, hi, h₁ hn, hNeg]

set_option maxHeartbeats 950000 in
/-- The normalized drift has a common weighted bound for every incident
amplitude supported almost everywhere in the same Fourier annulus. -/
theorem selectedCutDrift_weighted_annulus (E : Shear c) (B : WhiteBasis)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ {f : Amp}, Amplitude f →
      (∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) →
      let g := dilate L (L • f)
      let a := L⁻¹ • dilate L⁻¹ (configuration ((E.form (shift g)).drift (-1 / c.hbar)))
      let w := weightAmp (labelWeight m) a
      Amplitude w ∧ normAmp w ≤ C * rareReturn_annularLog δ L ^ (m+6) * normAmp f ^ 2 := by
  obtain ⟨C, hC, hDrift⟩ := rareReturn_annular_drift E hδ hM
  let τ := -1 / c.hbar
  let A := 2 + 2/δ + (4 * Real.pi / 3) + 2 * (1 + M)
  let D := 12 * C * |τ|
  have hA : 0 < A := by dsimp [A]; positivity [Real.pi_pos]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨1 + D * (2*A)^(m+6), by positivity, ?_⟩
  intro L hL f hf hSupport g a w
  let H := rareReturn_annularLog δ L
  let r := δ / (2 * H)
  let R := 2 * (1 + M) * H
  let d := (E.form (shift g)).drift τ
  let v := (dilationFrame hL).symm d
  have hH : 1 ≤ H := le_max_left _ _
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hg : Amplitude g := dilate_valid hL (line_valid hf L)
  obtain ⟨hSup, hn⟩ := (hDrift hL (shift g) B (selectedCut_shift_support hf hL hSupport) τ 0).1
  have he : r/L = δ/(2*L*H) := by dsimp [r]; rw [div_div]; ring_nf
  have hSup' : ∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep d k = 0 := by
    simpa only [he, d, R, H] using hSup
  obtain ⟨hW, hNorm⟩ := weighted_configuration_band m hr hR (undilated_configuration_support hL hSup')
  have hShift : ‖shift g‖ ≤ L * (2 * normAmp f) := by
    have h := shift_bound hg
    have he : g = L • dilate L f := dilate_smul_amp L L f
    have hn : normAmp (L • dilate L f) = L * normAmp f := by
      simpa only [mul_one, abs_of_pos hL] using normAmp_strength hL hf 1
    rw [he, hn] at h
    rw [he]
    exact h.trans_eq (mul_left_comm 2 L (normAmp f))
  have hd : ‖v‖ ≤ D * H^4 * L * normAmp f ^ 2 := by
    rw [show ‖v‖ = ‖d‖ from (dilationFrame hL).symm.norm_map d]
    refine hn.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hShift 2) (by positivity)).trans_eq ?_)
    dsimp only [D, H]
    field_simp
    ring
  have hProd : (1+R)^m * (1+r^(-3/4 : ℝ)) * H^4 ≤ (2*A*H)^(m+6) := by
    refine le_trans ?_ (response_annular_budget_bounds hδ hM hH m).2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right hR) (Nat.le_succ m)) (by positivity))
      (by positivity)
  have hEq := selectedCutCenter_ae_responseLargeKickCenter E hL f
  rw [selectedCutCenter_eq_add_drift E hL f] at hEq
  have ha : a =ᵐ[volume] (L⁻¹ : ℂ) • configuration v := hEq.mono fun k hk => by
    change f k + a k = f k + (L⁻¹ : ℂ) • configuration v k at hk
    exact add_left_cancel hk
  let W := weightAmp (labelWeight m) (configuration v)
  have hwEq : w =ᵐ[volume] (L⁻¹ : ℂ) • W := by
    have h := ha.mono fun k hk => congrArg (fun q : Component → ℂ => labelWeight m k • q) hk
    change w =ᵐ[volume] weightAmp (labelWeight m) ((L⁻¹ : ℂ) • configuration v) at h
    simpa only [weighted_amp_smul] using h
  refine ⟨(amplitude_congr hwEq).2 (amplitude_smul _ hW), ?_⟩
  rw [normAmp_congr hwEq, normAmp_smul_eq hW, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL.le]
  calc
    L⁻¹ * normAmp W ≤ L⁻¹ * ((1+R)^m * (1+r^(-3/4 : ℝ)) * ‖v‖) :=
      mul_le_mul_of_nonneg_left hNorm (inv_nonneg.mpr hL.le)
    _ ≤ L⁻¹ * ((1+R)^m * (1+r^(-3/4 : ℝ)) * (D * H^4 * L * normAmp f ^ 2)) := by
      gcongr
    _ = D * ((1+R)^m * (1+r^(-3/4 : ℝ)) * H^4) * normAmp f ^ 2 := by field_simp
    _ ≤ D * (2*A*H)^(m+6) * normAmp f ^ 2 := by gcongr
    _ ≤ (1 + D * (2*A)^(m+6)) * H^(m+6) * normAmp f ^ 2 := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (by positivity)) (sq_nonneg _)

/-- One constant bounds all selected centers with the same annulus and
budget on the original weighted amplitude, uniformly in the radius. -/
theorem selectedCutCenter_weighted_annulus (E : Shear c) (B : WhiteBasis)
    {δ M U : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hU : 0 ≤ U) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ {f : Amp}, Amplitude f →
      (∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) →
      Amplitude (weightAmp (labelWeight m) f) → normAmp (weightAmp (labelWeight m) f) ≤ U →
      let F := weightAmp (labelWeight m) (selectedCutCenter E L (dilate L (L • f)))
      Amplitude F ∧ normAmp F ≤ C * rareReturn_annularLog δ L ^ (m+6) := by
  obtain ⟨C, hC, hDrift⟩ := selectedCutDrift_weighted_annulus E B hδ hM m
  refine ⟨U + C * U^2 + 1, by positivity, ?_⟩
  intro L hL f hf hSupport hfW hfN F
  obtain ⟨ha, haN⟩ := hDrift hL hf hSupport
  have hUnweighted := (bare_norm_le_weighted hf m hfW).trans hfN
  have hH : 1 ≤ rareReturn_annularLog δ L ^ (m+6) := one_le_pow₀ (le_max_left _ _)
  have hNorm : C * rareReturn_annularLog δ L ^ (m+6) * normAmp f ^ 2 ≤
      C * rareReturn_annularLog δ L ^ (m+6) * U ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hUnweighted 2) (by positivity)
  dsimp only [F]
  rw [selectedCutCenter_eq_add_drift E hL f, weighted_amp_add]
  refine ⟨amplitude_add hfW ha, (normAmp_add_bound hfW ha).trans ?_⟩
  refine (add_le_add hfN (haN.trans hNorm)).trans ?_
  calc
    _ ≤ U * rareReturn_annularLog δ L ^ (m+6) + C * rareReturn_annularLog δ L ^ (m+6) * U^2 :=
      add_le_add (le_mul_of_one_le_right hU hH) le_rfl
    _ = (U + C * U^2) * rareReturn_annularLog δ L ^ (m+6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end QG.Scalar.Integration
