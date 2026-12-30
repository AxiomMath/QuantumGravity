import QG.Approximation.Symbols.Flat
import QG.Scalar.Fields.Newton.Cubic.NewtonPositiveLoads
import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick

/-! A nonzero quadrature on every physical Newton entry. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open private shift_dilate_eq_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option autoImplicit false

variable {c : Constants}

private theorem momentum_shift_zero (v : Test) : commutingShift (momentumPulse v) = 0 := by
  funext k i
  have hz : transform (0 : Test) k = 0 := by
    rw [← Labels.transformSchwartz_apply, map_zero, zero_apply]
  rcases i with ij | u
  · simpa [momentumPulse, commutingShift, fourierSlice, sc] using hz
  · cases u
    simp [momentumPulse, commutingShift, fourierSlice_zero, sc]

private theorem escape_sensor_drift (A : Shear c) (z g : Label)
    (hd : commutingShift z = 0 ∨ commutingShift g = 0) {L : ℝ} (hL : 0 < L) :
    2 * (pairAmp (responseLargeKickCenterLabel A hL (amplitude c.hbar z))
      (amplitude c.hbar g)).im = sigma z g / c.hbar := by
  let f := amplitude c.hbar z
  let u := amplitude c.hbar g
  let d := (dilationFrame hL).symm ((A.form (shift (dilate L (L • f)))).drift (-1 / c.hbar))
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hu : Amplitude u := amplitude_valid c.quantum g
  have hzero : ⟪d, shift u⟫_ℝ = 0 := by
    rcases hd with hz | hg
    · have hs : shift (L • f) = 0 := by
        change shift ((L : ℂ) • amplitude c.hbar z) = 0
        rw [shift_smul L hf, shift_zero_of_commuting c.quantum hz, smul_zero]
      have hForm : riesz (A.form 0).L = 0 := by
        apply ext_inner_right ℝ
        intro v
        exact (riesz_apply (A.form 0).L v).trans ((A.form_L 0 v).trans (by simp))
      have hd : d = 0 := by
        unfold d
        rw [shift_dilate_eq_zero hL (line_valid hf L) hs, WickForm.drift, hForm, smul_zero, map_zero]
      rw [hd, inner_zero_left]
    · exact (congrArg (inner ℝ d) (shift_zero_of_commuting c.quantum hg)).trans (inner_zero_right _)
  rw [Boson.shift_inner d hu] at hzero
  have hIm : (pairAmp (configuration d) u).im = 0 := by linarith only [hzero]
  change 2 * (pairAmp (f + (L⁻¹ : ℂ) • configuration d) u).im = _
  rw [pair_add_left hf (amplitude_smul _ (config_valid d)) hu, pair_smul_left]
  simp only [Complex.add_im, Complex.mul_im, ← Complex.ofReal_inv, Complex.conj_ofReal,
    Complex.ofReal_im, hIm, mul_zero, zero_mul, add_zero]
  rw [amplitude_sigma c.quantum]
  field_simp [c.quantum.ne']
  ring

/-- The auxiliary quadrature may depend on the ray and its fixed strength,
but it is independent of the dilation. On a pure momentum launch the
affine drift vanishes. On a configuration launch the drift pairs to zero
against the momentum quadrature. -/
theorem newton_escape_sensor (A : Shear c) {p q f : Test} {E : TT} {z h : Label}
    (hz : NewtonTrial p q f E z h) (hc : calibrationData p q f E) {a : ℝ} (ha : 0 < a) :
    ∃ (g : Label) (b : ℝ), b ≠ 0 ∧ ∀ {L : ℝ} (hL : 0 < L),
      2 * (pairAmp (responseLargeKickCenterLabel A hL (amplitude c.hbar (a • z)))
        (amplitude c.hbar g)).im = b := by
  have hne := smul_ne_zero ha.ne' (hz.ne_zero hc)
  have hpure : ∃ v : Test, a • z = momentumPulse v ∨ a • z = configPulse v := by
    rcases hz with ⟨i,j,rfl,_⟩ | ⟨j,rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨a • (fairSign i • p + fairSign j • q), Or.inl (by simp [momentumPulse])⟩
    · exact ⟨a • (fairSign j • q), Or.inl (by simp [momentumPulse])⟩
    · exact ⟨a • f, Or.inr (by simp [configPulse])⟩
  obtain ⟨v, hv⟩ := hpure
  have hflat : flat (0 : Slice) 0 = 0 := by rw [Approximation.flat_eq_inner, map_zero, inner_zero_left]
  rcases hv with he | he <;> rw [he] at hne ⊢
  · have h0 : (0, v) ≠ (0 : Slice) := fun h => hne (Prod.ext rfl h)
    have hs : sigma (momentumPulse v) (configPulse v) ≠ 0 := by
      simpa only [sigma, momentumPulse, configPulse, hflat, zero_sub, neg_ne_zero] using
        (Approximation.flat_pos _ h0).ne'
    exact ⟨configPulse v, _, div_ne_zero hs c.quantum.ne',
      fun hL => escape_sensor_drift A _ _ (Or.inl (momentum_shift_zero v)) hL⟩
  · have h0 : (0, v) ≠ (0 : Slice) := fun h => hne (Prod.ext h rfl)
    have hs : sigma (configPulse v) (momentumPulse v) ≠ 0 := by
      simpa only [sigma, momentumPulse, configPulse, hflat, sub_zero] using
        (Approximation.flat_pos _ h0).ne'
    exact ⟨momentumPulse v, _, div_ne_zero hs c.quantum.ne',
      fun hL => escape_sensor_drift A _ _ (Or.inr (momentum_shift_zero v)) hL⟩

end QG.Scalar.Laboratory
