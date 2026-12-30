import QG.Boson.AmpSpace
import QG.Boson.LabelBounds

/-! The imaginary radial term cancels in real weighted pairings. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false

/-- A real scalar multiplier times the imaginary unit leaves the real
pairing of the centre with its velocity unchanged under any real weight. -/
theorem newton_radial_pairing {f g v : Amp} (w r : Space3 → ℝ)
    (hf : Amplitude (weightAmp w f)) (hg : Amplitude (weightAmp w g))
    (hv : Amplitude (weightAmp w v))
    (he : ∀ᵐ k ∂volume, g k = v k + (Complex.I * (r k : ℂ)) • f k) :
    (pairAmp (weightAmp w f) (weightAmp w g)).re =
      (pairAmp (weightAmp w f) (weightAmp w v)).re := by
  unfold pairAmp
  rw [← RCLike.re_eq_complex_re, ← integral_re (amplitude_integrable hf hg),
    ← integral_re (amplitude_integrable hf hv)]
  apply integral_congr_ae
  filter_upwards [he] with k hk
  simp only [RCLike.re_eq_complex_re, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hWeighted : weightAmp w g k i =
      weightAmp w v k i + (Complex.I * (r k : ℂ)) * weightAmp w f k i := by
    simp only [weightAmp, hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hWeighted, mul_add, Complex.add_re]
  have hPure (a : ℂ) : (conj a * ((Complex.I * (r k : ℂ)) * a)).re = 0 := by
    rw [show conj a * ((Complex.I * (r k : ℂ)) * a) =
      (Complex.I * (r k : ℂ)) * (a * conj a) by ring, Complex.mul_conj]
    simp [Complex.mul_re]
  rw [hPure, add_zero]

/-- Only the weighted norm of the remainder enters the relative real
pairing bound. -/
theorem newton_radial_pairing_bound {f g v : Amp} (w r : Space3 → ℝ)
    (hf : Amplitude (weightAmp w f)) (hg : Amplitude (weightAmp w g))
    (hv : Amplitude (weightAmp w v))
    (he : ∀ᵐ k ∂volume, g k = v k + (Complex.I * (r k : ℂ)) • f k)
    {L : ℝ} (hb : normAmp (weightAmp w v) ≤ L * normAmp (weightAmp w f) / 4000) :
    |(pairAmp (weightAmp w f) (weightAmp w g)).re| ≤
      L * normAmp (weightAmp w f)^2 / 4000 := by
  rw [newton_radial_pairing w r hf hg hv he]
  calc
    _ ≤ ‖pairAmp (weightAmp w f) (weightAmp w v)‖ := Complex.abs_re_le_norm _
    _ ≤ normAmp (weightAmp w f) * normAmp (weightAmp w v) := pair_bound hf hv
    _ ≤ normAmp (weightAmp w f) * (L * normAmp (weightAmp w f) / 4000) :=
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = _ := by ring

end QG.Scalar.Laboratory
