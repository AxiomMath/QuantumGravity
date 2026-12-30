import QG.Scalar.Laboratory.Communication.Probes.ProbeLine

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Fields QG.Spectral
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def single (P : WickForm) (d a b : Amp) (z : ℂ) : ℂ :=
  (P.B (shift a) (shift (Complex.I • d)) : ℂ) +
    z * P.B (shift b) (shift (Complex.I • d))

theorem cross (P : WickForm) {d : Amp} (hd : Amplitude d) (a b : Amp) (z : ℂ) :
    (ordinary d hd).coefficient (wick P) a b z + (wick P).coefficient (ordinary d hd) a b z =
      2 * ((ordinary d hd).scalar a b z * quadratic_amount P a b z - single P d a b z) := by
  have hPair (k : Amp) :
      pairAmp d (P.quadraticVelocity k) + pairAmp (P.quadraticVelocity k) d =
        -2 * (P.B (shift k) (shift (Complex.I • d)) : ℂ) := by
    let Q := P.quadraticPart.translated (shift k)
    let u := Q.drift 1
    have hDrift : ⟪u, shift (Complex.I • d)⟫_ℝ = -2 * P.B (shift k) (shift (Complex.I • d)) := by
      change ⟪(-1 : ℝ) • riesz Q.L, shift (Complex.I • d)⟫_ℝ = _
      erw [real_inner_smul_left (riesz Q.L) (shift (Complex.I • d)) (-1), riesz_apply]
      simp only [Q, WickForm.translated, WickForm.quadraticPart, zero_add]
      change (-1 : ℝ) * (2 * P.B (shift k) (shift (Complex.I • d))) = _
      ring
    have hShift := QG.Boson.shift_inner u (amplitude_smul Complex.I hd)
    rw [pair_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at hShift
    have hRe : (pairAmp (configuration u) d).re = -P.B (shift k) (shift (Complex.I • d)) := by
      linarith only [hDrift, hShift]
    change pairAmp d (configuration u) + pairAmp (configuration u) d = _
    rw [← pair_conj (configuration u) d]
    calc
      _ = (2 : ℂ) * ((pairAmp (configuration u) d).re : ℂ) := by
        rw [Complex.re_eq_add_conj]
        ring
      _ = _ := by rw [hRe, Complex.ofReal_neg]; ring
  simp only [coefficient, velocity, direction, step, smul_zero, add_zero]
  rw [pair_add_right (P.quadraticVelocity_valid a)
    (amplitude_smul z (P.quadraticVelocity_valid b)) hd,
    pair_add_left (P.quadraticVelocity_valid a)
      (amplitude_smul (conj z) (P.quadraticVelocity_valid b)) hd]
  simp only [pair_smul_right, pair_smul_left, starRingEnd_apply, star_star, scalar, single]
  linear_combination hPair a + z * hPair b

end QG.Scalar.Measurements.Laboratory.ProbeTerm
