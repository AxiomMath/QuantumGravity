import QG.Scalar.Measurements.Area.Exterior.Readout
import QG.Scalar.Measurements.Area.Synthesis.WhiteAngular

/-! The normalized real frame targets for the deterministic slot theorem. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone QG.Scalar.Measurements.Area.Synthesis
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

open private imagPart realPart_real imagPart_real
  from QG.Scalar.Measurements.Area.Synthesis.WhiteCoordinates
open private dialScreenPoint dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private highCoord_iff from QG.Scalar.Measurements.Area.Synthesis.WhiteAngular
open private frame_reflection from QG.Boson.RealFrame.Space

private theorem whiteParts_support {T : ℝ} {f : Amp} (hf : Amplitude f)
    (h : ∀ᵐ p ∂volume, T < ‖p‖ → f p = 0) :
    whiteInfraredCut T (whiteReal f hf) = whiteReal f hf ∧
      whiteInfraredCut T (whiteImag f hf) = whiteImag f hf := by
  have hParts : ∀ᵐ p ∂volume, T < ‖p‖ →
      ((1 / 2 : ℂ) • (rotateScalar f + realMate (rotateScalar f))) p = 0 ∧ imagPart f p = 0 := by
    filter_upwards [h, frame_reflection.ae h] with p hp hn hpT
    have hNeg : f (-p) = 0 := hn (by simpa only [norm_neg] using hpT)
    have hPos : f p = 0 := hp hpT
    constructor <;> funext i <;> by_cases hi : i = sc <;>
      first
      | change ((1 / 2 : ℂ) • (rotateScalar f + realMate (rotateScalar f))) p i = 0
        simp [rotateScalar, signAmp, undoScalar, realMate, hi, hNeg, hPos]
      | change ((-Complex.I / 2 : ℂ) • (rotateScalar f + (-1 : ℂ) • realMate (rotateScalar f))) p i = 0
        simp [rotateScalar, signAmp, undoScalar, realMate, hi, hNeg, hPos]
  constructor
  · apply (whiteInfraredCut_eq_self_iff_physicalSupport T _).mpr
    filter_upwards [realFrameOfAmp_rep _ (realPart_real hf), hParts] with p hp hpp hPT
    exact hp.trans (hpp hPT).1
  · apply (whiteInfraredCut_eq_self_iff_physicalSupport T _).mpr
    filter_upwards [realFrameOfAmp_rep _ (imagPart_real hf), hParts] with p hp hpp hPT
    exact hp.trans (hpp hPT).2

private theorem whiteRadial_zero_of_screen_zero {t : ℝ} {u : realFrameSpace} {j : ModeIndex}
    (h : areaEnclosureScreenCoordinates t
      (dialScreenPoint (frameRep u) (frameRep_real u).1) j = 0) :
    whiteRadialEquiv u j = 0 := by
  have hS : dialScreenPoint (frameRep u) (frameRep_real u).1 = whiteScreenInclusion u :=
    Subtype.ext (dialScreen_rep (whiteScreenInclusion u))
  have hZero := (highCoord_iff 0 (frameRep_real u).1 j).mpr
    ((highCoord_iff t (frameRep_real u).1 j).mp h)
  rw [hS] at hZero
  apply Lp.ext
  rw [whiteRadialEquiv_apply]
  have hp := whiteRadial_apply_ae u j
  rw [hZero] at hp
  filter_upwards [hp, Lp.coeFn_zero ℂ 2 areaRadialMeasure, Lp.coeFn_zero ℝ 2 areaRadialMeasure]
    with p hR hC hZ
  simp only [Pi.zero_apply] at hC hZ
  rw [hR, hC, mul_zero, Complex.zero_re, hZ]

/-- Both normalized slot targets have norm at most one, physical momentum
at most `T`, and angular degree at most `T` on the same marked inverse. -/
theorem projectedWhiteTargets_bounds {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : QG.Canonical.Null.FlatInverse e H I)
    (hB : B.inverse = (markedModeInverse c I).inverse) {Y : Profile}
    (hY : smoothList Y I.range) (T : ℝ) :
    let f := projectedAmplitude c hY T
    let hf := projectedAmplitude_valid c hY T
    let d := max 1 (normAmp (B.test Y))
    let u := d⁻¹ • whiteImag f hf
    let v := (-d⁻¹) • whiteReal f hf
    (‖u‖ ≤ 1 ∧ whiteInfraredCut T u = u ∧
      ∀ j, T < (j.degree : ℝ) → whiteRadialEquiv u j = 0) ∧
    (‖v‖ ≤ 1 ∧ whiteInfraredCut T v = v ∧
      ∀ j, T < (j.degree : ℝ) → whiteRadialEquiv v j = 0) := by
  intro f hf d u v
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  have hFd : normAmp f ≤ d := by
    refine (projectedAmplitude_norm_le c hY T).trans ?_
    have hEq : B.test Y = (markedModeInverse c I).inverse (transformShape Y) := by
      rw [QG.Canonical.Null.FlatInverse.test, hB]
    rw [← hEq]
    exact le_max_right _ _
  have hSq := whiteCoordinates_norm_sq hf
  have hAmp : 0 ≤ normAmp f := Real.sqrt_nonneg _
  have hRe : ‖whiteReal f hf‖ ≤ normAmp f :=
    (sq_le_sq₀ (norm_nonneg _) hAmp).mp (by
      nlinarith only [hSq, sq_nonneg ‖whiteImag f hf‖])
  have hIm : ‖whiteImag f hf‖ ≤ normAmp f :=
    (sq_le_sq₀ (norm_nonneg _) hAmp).mp (by
      nlinarith only [hSq, sq_nonneg ‖whiteReal f hf‖])
  obtain ⟨hCutR, hCutI⟩ := whiteParts_support hf (projectedAmplitude_support c hY T)
  have hHigh (j : ModeIndex) (hj : T < (j.degree : ℝ)) :
      whiteRadialEquiv (whiteReal f hf) j = 0 ∧ whiteRadialEquiv (whiteImag f hf) j = 0 := by
    obtain ⟨hR, hI⟩ := projectedWhiteCoordinates_high c hY T j hj
    exact ⟨whiteRadial_zero_of_screen_zero hR, whiteRadial_zero_of_screen_zero hI⟩
  have hScale (a : ℝ) (w : realFrameSpace) (ha : ‖a‖ = d⁻¹) (hw : ‖w‖ ≤ normAmp f)
      (hCut : whiteInfraredCut T w = w) (hDeg : ∀ j, T < (j.degree : ℝ) → whiteRadialEquiv w j = 0) :
      ‖a • w‖ ≤ 1 ∧ whiteInfraredCut T (a • w) = a • w ∧
        ∀ j, T < (j.degree : ℝ) → whiteRadialEquiv (a • w) j = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, ha]
      exact (mul_le_mul_of_nonneg_left (hw.trans hFd) (inv_nonneg.mpr hd.le)).trans_eq
        (inv_mul_cancel₀ hd.ne')
    · rw [(whiteInfraredCut T).map_smul, hCut]
    · intro j hj
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, hDeg j hj, smul_zero]
  constructor
  · exact hScale _ _ (Real.norm_of_nonneg (inv_nonneg.mpr hd.le)) hIm hCutI
      (fun j hj => (hHigh j hj).2)
  · exact hScale _ _ (by rw [norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]) hRe hCutR
      (fun j hj => (hHigh j hj).1)

end QG.Scalar.Measurements.Area.Exterior
