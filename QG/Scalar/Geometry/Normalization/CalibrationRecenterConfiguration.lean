import QG.Scalar.Geometry.Normalization.RecenterShear
import QG.Boson.RealFrame.Space
import QG.Boson.LabelShift

/-! The prescribed recentering is unique as an amplitude and stays
in the configuration subspace on the physical slice. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration

variable {c : Constants} {x : Realized c} {p : Prior} {n : ℕ} {S : Tangent}

private theorem annular_smul (a : ℂ) {f : Amp} (hf : Annular f) : Annular (a • f) := by
  obtain ⟨l, u, hl, hu, hs⟩ := hf.2.2
  refine ⟨amplitude_smul a hf.1, fun i m => contDiff_const.mul (hf.2.1 i m), l, u, hl, hu, ?_⟩
  intro k hk
  funext i
  simp [hs k hk]

theorem recentered_eq_ae (D : Difference p n S) (R : ℝ) {u v : Amp}
    (hu : recentered D x R u) (hv : recentered D x R v) :
    u =ᵐ[volume] v := by
  let z := u + (-1 : ℂ) • v
  have hz : Amplitude z := amplitude_add hu.1 (amplitude_smul _ hv.1)
  have hs {f : Amp} (hf : Annular f) : (pairAmp u f).im = (pairAmp v f).im := by
    have h := (hu.2.2 f hf).trans (hv.2.2 f hf).symm
    unfold signal at h
    linarith
  have hp {f : Amp} (hf : Annular f) : pairAmp u f = pairAmp v f := by
    apply Complex.ext
    · have h := hs (annular_smul Complex.I hf)
      simpa only [pair_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add] using h
    · exact hs hf
  have hzero (i : ℕ) : pairAmp (p.e i) z = 0 := by
    have hf := p.modes.2 i
    have hh : pairAmp z (p.e i) = 0 := by
      dsimp only [z]
      rw [pair_add_left hu.1 (amplitude_smul _ hv.1) hf.1, pair_smul_left, hp hf]
      simp
    rw [← pair_conj z, hh, map_zero]
  have htotal := real_frame_complex_total p.modes.1 hz hzero
  filter_upwards [htotal] with k hk
  have hx : u k + (-1 : ℂ) • v k = 0 := hk
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero] using hx

theorem recentered_shift_zero (D : Difference p n S) {R : ℝ} (hL : 0 < length c R)
    {u : Amp} (hu : recentered D x R u) : shift (dilate (length c R) u) = 0 := by
  obtain ⟨v, hv, hv₀⟩ := recentered_configuration_exists D x R hL
  have he : dilate (length c R) u =ᵐ[volume] dilate (length c R) v := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
      (recentered_eq_ae D R hu hv)] with k hk
    funext i
    simp only [dilate, hk]
  exact (shift_congr (dilate_valid hL hu.1) (dilate_valid hL hv.1) he).trans hv₀

end QG.Scalar.Geometry
