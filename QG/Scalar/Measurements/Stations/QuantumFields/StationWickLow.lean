import QG.Scalar.Measurements.Stations.QuantumFields.StationWickFibre
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickSupport
import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows
import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! Recover a low real white label from a weighted screened one-body vector. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Scalar.Laboratory

open private weight_shiftAmp from QG.Boson.Removal.Spin
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private weighted_amp_of_bound normAmp_weighted_le from
  QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private stationWickPull_energyMeasurable stationWickPull_energyEven from
  QG.Scalar.Measurements.Stations.QuantumFields.StationWickPull

attribute [local instance] InnerProductSpace.complexToReal faceOneBodyRealNormed

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 512

private def stationWickLow_band (c : Constants) (T : ℝ) : Set Space3 :=
  {k | c.hbar * ‖k‖ ≤ T}

private def stationWickLow_energyWeight (c : Constants) (k : Space3) : ℝ :=
  1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹

private theorem stationWickLow_measurableBand (c : Constants) (T : ℝ) :
    MeasurableSet (stationWickLow_band c T) :=
  measurableSet_le (stationWickPull_energyMeasurable c) measurable_const

private theorem stationWickLow_measurableWeight (c : Constants) :
    Measurable (stationWickLow_energyWeight c) :=
  measurable_const.add ((stationWickPull_energyMeasurable c).sqrt.inv)

private theorem stationWickLow_one_le (c : Constants) (k : Space3) :
    1 ≤ stationWickLow_energyWeight c k :=
  le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))

private def stationWickLow_multiplier (c : Constants) (T : ℝ) : Space3 → ℝ :=
  (stationWickLow_band c T).indicator fun k => (stationWickLow_energyWeight c k)⁻¹

private theorem stationWickLow_measurableMultiplier (c : Constants) (T : ℝ) :
    Measurable (stationWickLow_multiplier c T) :=
  (stationWickLow_measurableWeight c).inv.indicator (stationWickLow_measurableBand c T)

private theorem stationWickLow_multiplier_le_one (c : Constants) (T : ℝ) (k : Space3) :
    |stationWickLow_multiplier c T k| ≤ 1 := by
  by_cases hk : k ∈ stationWickLow_band c T
  · rw [stationWickLow_multiplier, indicator_of_mem hk,
      abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (stationWickLow_one_le c k)))]
    exact inv_le_one_of_one_le₀ (stationWickLow_one_le c k)
  · rw [stationWickLow_multiplier, indicator_of_notMem hk, abs_zero]
    exact zero_le_one

private def stationWickLow_amp (c : Constants) (T : ℝ) (z : FaceOneBody) : Amp :=
  weightAmp (stationWickLow_multiplier c T) (frameRep z)

private theorem stationWickLow_valid (c : Constants) (T : ℝ) (z : FaceOneBody) :
    Amplitude (stationWickLow_amp c T z) :=
  weighted_amp_of_bound (faceOneBodyBand_valid z) (stationWickLow_measurableMultiplier c T)
    zero_le_one (stationWickLow_multiplier_le_one c T)

/-- Undo the inverse half-energy weight on the low band, then apply the real
white shift. -/
def stationWickLow (c : Constants) (T : ℝ) : FaceOneBody →ₗ[ℝ] realFrameSpace where
  toFun z := shift (stationWickLow_amp c T z)
  map_add' x y := by
    rw [← shift_add (stationWickLow_valid c T x) (stationWickLow_valid c T y)]
    refine shift_congr (stationWickLow_valid c T (x+y))
      (amplitude_add (stationWickLow_valid c T x) (stationWickLow_valid c T y)) ?_
    filter_upwards [frameRep_add (x : RealFrameAmbient) (y : RealFrameAmbient)] with k hk
    let a : ℂ := stationWickLow_multiplier c T k
    change a • frameRep ((x : RealFrameAmbient) + (y : RealFrameAmbient)) k =
      a • frameRep x k + a • frameRep y k
    rw [hk, Pi.add_apply, smul_add]
  map_smul' r x := by
    change shift (stationWickLow_amp c T (r • x)) = r • shift (stationWickLow_amp c T x)
    rw [← shift_smul r (stationWickLow_valid c T x)]
    refine shift_congr (stationWickLow_valid c T (r • x))
      (amplitude_smul _ (stationWickLow_valid c T x)) ?_
    filter_upwards [frameRep_smul (r : ℂ) (x : RealFrameAmbient)] with k hk
    let a : ℂ := stationWickLow_multiplier c T k
    change a • frameRep ((r : ℂ) • (x : RealFrameAmbient)) k =
      (r : ℂ) • (a • frameRep x k)
    rw [hk, Pi.smul_apply, smul_comm a (r : ℂ)]

private theorem stationWickLow_frame_norm (z : FaceOneBody) : normAmp (frameRep z) = ‖z‖ := by
  rw [← ampLp_norm (faceOneBodyBand_valid z), ampLp_faceOneBodyBand_rep]
  rfl

/-- The real shift has a low-band amplitude witness bounded by the norm of
the original weighted one-body vector. -/
theorem stationWickLow_exists_amp (c : Constants) (T : ℝ) (z : FaceOneBody) :
    ∃ g : Amp, Amplitude g ∧ normAmp g ≤ ‖z‖ ∧
      (∀ᵐ k ∂volume, T < c.hbar * ‖k‖ → g k = 0) ∧ shift g = stationWickLow c T z := by
  refine ⟨stationWickLow_amp c T z, stationWickLow_valid c T z, ?_, ?_, rfl⟩
  · change normAmp (weightedAmp (frameRep z) (stationWickLow_multiplier c T)) ≤ ‖z‖
    rw [← stationWickLow_frame_norm z, ← one_mul (normAmp (frameRep z))]
    exact normAmp_weighted_le (faceOneBodyBand_valid z) (stationWickLow_measurableMultiplier c T)
      zero_le_one (stationWickLow_multiplier_le_one c T)
  · refine ae_of_all _ fun k hk => ?_
    have hk' : k ∉ stationWickLow_band c T := not_le_of_gt hk
    simp [stationWickLow_amp, stationWickLow_multiplier, weightAmp, indicator_of_notMem hk']

private theorem stationWickLow_removal_le (c : Constants) (k : Space3) :
    removalWeight k ≤ (1 + Real.sqrt c.hbar) * stationWickLow_energyWeight c k := by
  have hRoot : ‖k‖ ^ (-1/2 : ℝ) = Real.sqrt c.hbar * (Real.sqrt (c.hbar * ‖k‖))⁻¹ := by
    rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul c.quantum.le, mul_inv_rev, mul_left_comm,
      mul_inv_cancel₀ (Real.sqrt_pos.2 c.quantum).ne', mul_one]
  unfold removalWeight stationWickLow_energyWeight
  rw [hRoot]
  nlinarith [Real.sqrt_nonneg c.hbar, inv_nonneg.mpr (Real.sqrt_nonneg (c.hbar * ‖k‖))]

/-- At every polynomial order the shifted low label has the station
removal weight, with a constant independent of the threshold and order. -/
theorem stationWickLow_weight (c : Constants) :
    ∃ D > (0 : ℝ), ∀ T : ℝ, 1 ≤ T → ∀ (z : FaceOneBody) (m : ℕ),
      Amplitude (weightAmp (stationWickWeight m) (frameRep (stationWickLow c T z))) ∧
      normAmp (weightAmp (stationWickWeight m) (frameRep (stationWickLow c T z))) ≤
        D * (1 + T / c.hbar)^m * ‖z‖ := by
  let D := 1 + Real.sqrt c.hbar
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨2 * D, by positivity, fun T hT z m => ?_⟩
  let B := D * (1 + T / c.hbar)^m
  have hB : 0 ≤ B := by dsimp only [B]; positivity [c.quantum, zero_le_one.trans hT]
  let g := stationWickLow_amp c T z
  let w (k : Space3) := stationWickWeight m k * stationWickLow_multiplier c T k
  have hw : Measurable w :=
    (((measurable_const.add measurable_norm).pow_const m).mul measurable_removalWeight).mul
      (stationWickLow_measurableMultiplier c T)
  have hwB (k : Space3) : |w k| ≤ B := by
    by_cases hk : k ∈ stationWickLow_band c T
    · have hRadius : ‖k‖ ≤ T / c.hbar := (le_div_iff₀ c.quantum).mpr (by
        simpa only [mul_comm] using (show c.hbar * ‖k‖ ≤ T from hk))
      have hWeight : 0 < stationWickLow_energyWeight c k :=
        zero_lt_one.trans_le (stationWickLow_one_le c k)
      have hRatio : removalWeight k * (stationWickLow_energyWeight c k)⁻¹ ≤ D := by
        rw [← div_eq_mul_inv, div_le_iff₀ hWeight]
        exact stationWickLow_removal_le c k
      dsimp only [w, stationWickWeight, stationWickLow_multiplier]
      rw [indicator_of_mem hk, mul_assoc,
        abs_of_nonneg (by positivity [removalWeight_nonneg k, hWeight])]
      have hp : (1 + ‖k‖)^m ≤ (1 + T / c.hbar)^m := by gcongr
      exact (mul_le_mul hp hRatio (by positivity [removalWeight_nonneg k, hWeight])
        (by positivity [c.quantum, zero_le_one.trans hT])).trans_eq (mul_comm _ _)
    · simpa only [w, stationWickLow_multiplier, indicator_of_notMem hk, mul_zero, abs_zero] using hB
  have he : weightAmp (stationWickWeight m) g = weightAmp w (frameRep z) := by
    funext k
    change (stationWickWeight m k : ℂ) •
      ((stationWickLow_multiplier c T k : ℂ) • frameRep z k) = (w k : ℂ) • frameRep z k
    rw [smul_smul, ← Complex.ofReal_mul]
  have hWeighted : Amplitude (weightAmp (stationWickWeight m) g) := by
    rw [he]
    exact weighted_amp_of_bound (faceOneBodyBand_valid z) hw hB hwB
  have hNorm : normAmp (weightAmp (stationWickWeight m) g) ≤ B * ‖z‖ := by
    rw [he, ← stationWickLow_frame_norm z]
    exact normAmp_weighted_le (faceOneBodyBand_valid z) hw hB hwB
  have hEven (k : Space3) : stationWickWeight m (-k) = stationWickWeight m k := by
    simp only [stationWickWeight, removalWeight, norm_neg]
  obtain ⟨hAmp, hShift⟩ := weighted_shift_bound (stationWickWeight m) hEven
    (stationWickLow_valid c T z) hWeighted
  refine ⟨hAmp, hShift.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hNorm (by norm_num)).trans_eq (by dsimp only [B]; ring)

/-- A one-body representative that already encodes the low weighted
amplitude recovers the complementary high-band projection of its shift. -/
theorem stationWickLow_eq_low (c : Constants) (T : ℝ) {f : Amp} (hf : Amplitude f)
    (z : FaceOneBody)
    (hz : frameRep z =ᵐ[volume] {k : Space3 | c.hbar * ‖k‖ ≤ T}.indicator
      (weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) f)) :
    stationWickLow c T z = stationWickSupport_low c T (shift f) := by
  let B := stationWickLow_band c T
  let g := B.indicator f
  have hg : Amplitude g := amplitude_indicator hf (stationWickLow_measurableBand c T)
  have he : stationWickLow_amp c T z =ᵐ[volume] g := by
    change frameRep z =ᵐ[volume] B.indicator (weightAmp (stationWickLow_energyWeight c) f) at hz
    filter_upwards [hz] with k hk
    change (stationWickLow_multiplier c T k : ℂ) • frameRep z k = B.indicator f k
    by_cases h : k ∈ B
    · have hw := (zero_lt_one.trans_le (stationWickLow_one_le c k)).ne'
      rw [stationWickLow_multiplier, indicator_of_mem h, indicator_of_mem h,
        hk, indicator_of_mem h]
      change (((stationWickLow_energyWeight c k)⁻¹ : ℝ) : ℂ) •
        ((stationWickLow_energyWeight c k : ℂ) • f k) = f k
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hw, Complex.ofReal_one, one_smul]
    · have h' : k ∉ stationWickLow_band c T := h
      rw [stationWickLow_multiplier, indicator_of_notMem h', indicator_of_notMem h,
        Complex.ofReal_zero, zero_smul]
  change shift (stationWickLow_amp c T z) = _
  rw [shift_congr (stationWickLow_valid c T z) hg he]
  let a := B.indicator (fun _ => (1 : ℝ))
  have hIndicator (v : Amp) : weightAmp a v = B.indicator v := by
    funext k
    by_cases hk : k ∈ B <;> simp [a, weightAmp, hk]
  have hEven (k : Space3) : a (-k) = a k := by
    have hBand : -k ∈ B ↔ k ∈ B := by
      change c.hbar * ‖-k‖ ≤ T ↔ c.hbar * ‖k‖ ≤ T
      rw [norm_neg]
    by_cases hk : k ∈ B
    · simp only [a, indicator_of_mem (hBand.mpr hk), indicator_of_mem hk]
    · simp only [a, indicator_of_notMem (fun h => hk (hBand.mp h)), indicator_of_notMem hk]
  have hShift : shiftAmp g = B.indicator (shiftAmp f) := by
    change shiftAmp (B.indicator f) = _
    rw [← hIndicator f, ← hIndicator (shiftAmp f)]
    exact (weight_shiftAmp a hEven f).symm
  let Q := faceHighBandWhite (stationWickPull_energyMeasurable c) (stationWickPull_energyEven c) T
  change shift g = shift f - Q (shift f)
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [shift_rep hg, shift_rep hf, frameRep_sub (shift f) (Q (shift f)),
    faceHighBandWhite_rep (stationWickPull_energyMeasurable c) (stationWickPull_energyEven c) T (shift f)]
    with k h₁ h₂ h₃ h₄
  rw [h₁, hShift, h₃, Pi.sub_apply, h₄, h₂]
  by_cases hk : k ∈ B
  · have hHigh : k ∉ {p : Space3 | T < c.hbar * ‖p‖} := by
      change ¬ T < c.hbar * ‖k‖
      exact not_lt_of_ge (show c.hbar * ‖k‖ ≤ T from hk)
    rw [indicator_of_mem hk, indicator_of_notMem hHigh, sub_zero]
  · have hHigh : k ∈ {p : Space3 | T < c.hbar * ‖p‖} := by
      change T < c.hbar * ‖k‖
      exact lt_of_not_ge (show ¬ c.hbar * ‖k‖ ≤ T from hk)
    rw [indicator_of_notMem hk, indicator_of_mem hHigh, h₂, sub_self]

end QG.Scalar.Measurements.Stations
