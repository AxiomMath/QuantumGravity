import QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Laboratory.NewtonExitShear

/-! Uniform comoving frequency moments of the actual fitted exit centre. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)
open private correction_inner from QG.Scalar.Fields.Operators.Centres
open private clipFrame_symmetric from QG.Scalar.Fields.Operators.Dual
open private frequency_toAmp_weight scaled_frequency_eq from QG.Scalar.Fields.Operators.Frequency
open private newton_drift_eq_correction from QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
open private dilate_congr_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem exit_center_scaled {c : Constants} (A : Shear c)
    {L : ℝ} (hL : 0 < L) (f : Amp) :
    centre A (L • dilate L f) =ᵐ[volume] L • dilate L (responseLargeKickCenterLabel A hL f) := by
  let g := dilate L (L • f)
  have hLinear (b : ℝ) (a : Amp) : dilate L (b • a) = b • dilate L a :=
    dilate_smul_amp L b a
  have hPhysical :
      L • dilate L (QG.Scalar.Integration.selectedCutCenter A L g) = centre A (L • dilate L f) := by
    rw [QG.Scalar.Integration.selectedCutCenter, hLinear, dilate_inverse hL,
      smul_smul, mul_inv_cancel₀ hL.ne', one_smul, QG.Scalar.Integration.cutWeylOrdinaryLabel]
    rw [show g = L • dilate L f from hLinear L f, newton_drift_eq_correction, centre]
  rw [← hPhysical]
  exact (dilate_congr_amp hL (QG.Scalar.Integration.selectedCutCenter_ae_responseLargeKickCenter A hL f)).mono
    fun _ hk => congrArg (fun z : Fibre => L • z) hk

private theorem exit_square_scaled {L : ℝ} (hL : 0 < L) (f : Amp) :
    L • weightAmp (fun k => ‖k‖ ^ 2) (L • dilate L f) =
      dilate L (weightAmp (fun k => ‖k‖ ^ 2) f) := by
  funext k i
  simp only [weightAmp, dilate, Pi.smul_apply, Complex.real_smul, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hL.le, mul_pow, Complex.ofReal_pow, Complex.ofReal_mul]
  ring

private theorem exit_dilate_bound {L B : ℝ} (hL : 0 < L) {f : Amp}
    (h : Amplitude (dilate L f) ∧ normAmp (dilate L f) ≤ B) :
    Amplitude f ∧ normAmp f ≤ B := by
  have hv := dilate_valid (inv_pos.mpr hL) h.1
  rw [show dilate L⁻¹ (dilate L f) = f by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) f] at hv
  exact ⟨hv, by simpa only [normAmp, dilate_pair hL] using h.2⟩

/-- The two clipped tests control the full squared multiplier in the configuration. -/
private theorem exit_square_of_dual (w : realFrameSpace) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ n v, |⟪w, clipFrame n (clipFrame n v)⟫_ℝ| ≤ B * ‖v‖) :
    Amplitude (weightAmp (fun k => ‖k‖ ^ 2) (configuration w)) ∧
      normAmp (weightAmp (fun k => ‖k‖ ^ 2) (configuration w)) ≤ B := by
  let f := frameRep w
  let cut (n : ℕ) := clipFrame n (clipFrame n w)
  let fcut (n : ℕ) := weightedAmp f (fun k => clipped n k ^ 2)
  let full := weightedAmp f (fun k => ‖k‖ ^ 2)
  have hf : Amplitude f := (frameRep_real w).1
  have he (n : ℕ) : frameRep (cut n) =ᵐ[volume] fcut n := by
    filter_upwards [clipFrame_rep n (clipFrame n w), clipFrame_rep n w] with k h₁ h₂
    rw [h₁]
    simp only [weightedAmp, h₂, fcut, f, smul_smul, pow_two]
  have hc (n : ℕ) : Amplitude (fcut n) :=
    (amplitude_congr (he n)).mp (frameRep_real (cut n)).1
  have hnorm (n : ℕ) : normAmp (fcut n) ≤ B := by
    rw [← normAmp_congr (he n), normAmp, realFrame_pair_rep, Complex.ofReal_re,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hh := h n (cut n)
    rw [clipFrame_symmetric, clipFrame_symmetric] at hh
    change |⟪cut n, cut n⟫_ℝ| ≤ B * ‖cut n‖ at hh
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hh
    rcases (norm_nonneg (cut n)).eq_or_lt with hz | hz
    · rw [← hz]
      exact hb
    · apply (mul_le_mul_iff_left₀ hz).mp
      simpa only [pow_two, mul_comm B] using hh
  have hm : AEStronglyMeasurable (packFrame full) volume := by
    change AEStronglyMeasurable (fun k : Space3 => ‖k‖ ^ 2 • packFrame f k) volume
    exact (measurable_norm.pow_const 2).aestronglyMeasurable.smul
      (packFrame_memLp f hf).aestronglyMeasurable
  have hp (n : ℕ) : MemLp (packFrame (fcut n)) 2 volume := packFrame_memLp _ (hc n)
  have hcut (n : ℕ) : eLpNorm (packFrame (fcut n)) 2 volume ≤ ENNReal.ofReal B := by
    rw [← eLpNorm_congr_ae (hp n).coeFn_toLp, ← Lp.enorm_def, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simpa only [ampLp, dite_eq_left (hc n)] using (ampLp_norm (hc n)).trans_le (hnorm n)
  have hlim : ∀ᵐ k ∂volume, Tendsto (fun n : ℕ => packFrame (fcut n) k) atTop
      (𝓝 (packFrame full k)) := by
    refine Eventually.of_forall fun k => tendsto_const_nhds.congr' ?_
    refine (eventually_ge_atTop ⌈‖k‖⌉₊).mono fun n hn => ?_
    have hnk := (Nat.le_ceil ‖k‖).trans (Nat.cast_le.mpr hn)
    change ‖k‖ ^ 2 • packFrame f k = clipped n k ^ 2 • packFrame f k
    rw [clipped, min_eq_right hnk]
  have hbound : eLpNorm (packFrame full) 2 volume ≤ ENNReal.ofReal B :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hcut)
      (fun n => (hp n).aestronglyMeasurable) hm hlim
  have hmem : MemLp (packFrame full) 2 volume :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  have hv : Amplitude full :=
    ⟨fun a => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp' hmem,
      hf.2.mono fun k hk => screen_smul ((‖k‖ ^ 2 : ℝ) : ℂ) hk⟩
  have hn : normAmp full ≤ B := by
    rw [← ampLp_norm hv]
    simp only [ampLp, dite_eq_left hv, Lp.norm_def]
    rw [eLpNorm_congr_ae (packFrame_memLp _ hv).coeFn_toLp]
    simpa only [ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  have hconfig : weightAmp (fun k => ‖k‖ ^ 2) (configuration w) = undoScalar full := by
    funext k a
    by_cases ha : a = sc <;>
      simp only [weightAmp, configuration, weightedAmp, full, f, undoScalar, ha,
        ite_true, ite_false, Pi.smul_apply, Complex.real_smul, smul_eq_mul, mul_left_comm]
  rw [hconfig]
  exact ⟨undo_valid hv, by simpa only [normAmp, undo_pair] using hn⟩

private theorem exit_linear_square (c : Constants) {Y : Amp} (hY : X 6 Y) :
    Amplitude (weightAmp (fun k => ‖k‖ ^ 2) (toAmp c Y)) ∧
      normAmp (weightAmp (fun k => ‖k‖ ^ 2) (toAmp c Y)) ≤
        (Real.sqrt c.hbar)⁻¹ * xNorm 6 Y := by
  let H := (Real.sqrt c.hbar)⁻¹
  let w (k : Space3) := H * (‖k‖ * Real.sqrt ‖k‖)
  have hH : 0 ≤ H := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hc (k : Space3) : ‖k‖ ^ 2 * (Real.sqrt (c.hbar * ‖k‖))⁻¹ = w k := by
    apply mul_left_cancel₀ hl.ne'
    calc
      _ = ‖k‖ * (ScalarModel.BH.frequency c k * (Real.sqrt (c.hbar * ‖k‖))⁻¹) := by
        unfold ScalarModel.BH.frequency
        ring
      _ = _ := by rw [frequency_toAmp_weight]; dsimp only [w, H]; ring
  have he : weightAmp (fun k => ‖k‖ ^ 2) (toAmp c Y) = weightAmp w Y := by
    funext k i
    simp only [weightAmp, toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      ← mul_assoc, ← Complex.ofReal_mul, hc]
  have hm : Measurable w :=
    measurable_const.mul (measurable_norm.mul (Real.continuous_sqrt.measurable.comp measurable_norm))
  have hw : Amplitude (weightAmp (fun k => bracket k ^ 6) Y) := hY
  rw [he]
  apply weightAmp_budget (amplitude_norm_of_order hY).1 hm hw hH
  intro k
  have hOne : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hNorm : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hRoot : Real.sqrt ‖k‖ ≤ bracket k :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (‖k‖ - 1 / 2)])
  rw [abs_of_nonneg (show 0 ≤ w k from mul_nonneg hH (by positivity)),
    abs_of_nonneg (pow_nonneg (zero_le_one.trans hOne) _)]
  apply mul_le_mul_of_nonneg_left _ hH
  calc
    _ ≤ bracket k ^ 2 := by
      rw [pow_two]
      exact mul_le_mul hNorm hRoot (Real.sqrt_nonneg _) (zero_le_one.trans hOne)
    _ ≤ bracket k ^ 6 := pow_le_pow_right₀ hOne (by decide)

/-- The first and second comoving frequency norms of the fitted exit centre
are bounded by one constant on the order-six ball at every positive scale. -/
theorem newton_exit_weights {c : Constants} (A : Shear c) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C ≥ (0 : ℝ), ∀ {Y : Amp}, X 6 Y → Amplitude (toAmp c Y) → xNorm 6 Y ≤ r →
      ∀ {L : ℝ} (hL : 0 < L),
        let f := responseLargeKickCenterLabel A hL (toAmp c Y)
        Amplitude (weightAmp (fun k => ‖k‖) f) ∧
          Amplitude (weightAmp (fun k => ‖k‖ ^ 2) f) ∧
          normAmp (weightAmp (fun k => ‖k‖) f) +
            normAmp (weightAmp (fun k => ‖k‖ ^ 2) f) ≤ C := by
  obtain ⟨B, _, hB⟩ := weakBound A r
  obtain ⟨D, hD, hS⟩ := newton_exit_shear_square A
  let C₁ := Real.sqrt B / c.length
  let C₂ := (Real.sqrt c.hbar)⁻¹ * r
  let C₃ := (3 / c.hbar) * (D * r ^ 2)
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hCoeff : 0 ≤ 3 / c.hbar := div_nonneg (by norm_num) c.quantum.le
  have hC₁ : 0 ≤ C₁ := div_nonneg (Real.sqrt_nonneg _) hl.le
  have hC₂ : 0 ≤ C₂ := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hr
  have hC₃ : 0 ≤ C₃ := mul_nonneg hCoeff (mul_nonneg hD (sq_nonneg _))
  refine ⟨C₁ + (C₂ + C₃), add_nonneg hC₁ (add_nonneg hC₂ hC₃), ?_⟩
  intro Y hY hAY hYr L hL f
  let u := L • dilate L (toAmp c Y)
  let q := correction A u
  have hCenter : centre A u =ᵐ[volume] L • dilate L f := exit_center_scaled A hL _
  have hOne :
      Amplitude (weightAmp (fun k => ‖k‖) f) ∧ normAmp (weightAmp (fun k => ‖k‖) f) ≤ C₁ := by
    obtain ⟨hv, hn⟩ := hB hY hAY hYr hL
    have hEq : weightedAmp (centre A u) (ScalarModel.BH.frequency c) =ᵐ[volume]
        dilate L (weightedAmp f (ScalarModel.BH.frequency c)) := by
      rw [← scaled_frequency_eq c f hL]
      exact hCenter.mono fun k hk => by simp only [weightedAmp, hk]
    obtain ⟨hh, hnorm⟩ := exit_dilate_bound hL
      ⟨(amplitude_congr hEq).mp hv,
        (normAmp_congr hEq).symm.trans_le (Real.le_sqrt_of_sq_le hn)⟩
    have he : weightedAmp f (ScalarModel.BH.frequency c) = c.length • weightAmp (fun k => ‖k‖) f := by
      funext k i
      simp only [ScalarModel.BH.frequency, weightAmp, weightedAmp, Pi.smul_apply, Complex.real_smul,
        smul_eq_mul, Complex.ofReal_mul, mul_assoc]
    rw [he] at hh hnorm
    have ha := line_valid hh c.length⁻¹
    rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at ha
    rw [normAmp_real_smul _ ha, abs_of_pos hl, mul_comm c.length] at hnorm
    exact ⟨ha, (le_div_iff₀ hl).mpr hnorm⟩
  let w := L • q
  have hDual (n : ℕ) (v : realFrameSpace) :
      |⟪w, clipFrame n (clipFrame n v)⟫_ℝ| ≤ C₃ * ‖v‖ := by
    let t := clipFrame n (clipFrame n v)
    have hInner : ⟪w, t⟫_ℝ = L * ⟪q, t⟫_ℝ := real_inner_smul_left q t L
    change |⟪w, t⟫_ℝ| ≤ C₃ * ‖v‖
    rw [hInner, show ⟪q, t⟫_ℝ = _ from correction_inner A u t,
      abs_mul, abs_mul, abs_of_pos hL, abs_of_nonneg hCoeff, mul_left_comm L]
    have h := (hS hY hAY hL n v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hYr 2) hD) (norm_nonneg v))
    exact (mul_le_mul_of_nonneg_left h hCoeff).trans_eq (by dsimp only [C₃]; ring)
  obtain ⟨hCorr, hCorrNorm⟩ := exit_square_of_dual w hC₃ hDual
  obtain ⟨hLinear, hLinearNorm⟩ := exit_linear_square c hY
  let ω (k : Space3) := ‖k‖ ^ 2
  have hEq : dilate L (weightAmp ω f) =ᵐ[volume]
      dilate L (weightAmp ω (toAmp c Y)) + weightAmp ω (configuration w) := by
    rw [← exit_square_scaled hL f, ← exit_square_scaled hL (toAmp c Y)]
    change L • weightAmp ω (L • dilate L f) =ᵐ[volume]
      L • weightAmp ω u + weightAmp ω (configuration w)
    filter_upwards [hCenter, config_smul L q] with k hk hc
    have hConfig : configuration w k = L • configuration q k := hc
    rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, weightAmp, weightAmp, weightAmp, ← hk,
      hConfig]
    change L • ((ω k : ℂ) • (u k + configuration q k)) =
      L • ((ω k : ℂ) • u k) + (ω k : ℂ) • (L • configuration q k)
    rw [smul_add, smul_add, smul_comm L (ω k : ℂ) (configuration q k)]
  have hLinD := dilate_valid hL hLinear
  obtain ⟨hSecond, hSecondNorm⟩ := exit_dilate_bound hL (B := C₂ + C₃)
    ⟨(amplitude_congr hEq).mpr (amplitude_add hLinD hCorr), by
      rw [normAmp_congr hEq]
      refine (normAmp_add_bound hLinD hCorr).trans (add_le_add ?_ hCorrNorm)
      simp only [normAmp, dilate_pair hL]
      exact hLinearNorm.trans (mul_le_mul_of_nonneg_left hYr (inv_nonneg.mpr (Real.sqrt_nonneg _)))⟩
  exact ⟨hOne.1, hSecond, add_le_add hOne.2 hSecondNorm⟩

end QG.Scalar.Laboratory
