import QG.Scalar.Laboratory.Communication.Probes.ProbeLine
import QG.Scalar.Laboratory.Communication.Apertures.CoherentLine

/-! The polarized ordinary scalar has the Stone phase of the
derivative probe, with the first amplitude on the creation side. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem ordinary_scalar {d f g : Amp} (hd : Amplitude d) (hf : Amplitude f) (hg : Amplitude g) :
    let a := (1/2 : ℂ) • (f + g)
    let b := (Complex.I / 2) • (f - g)
    (ordinary d hd).scalar a b Complex.I = Complex.I * (pairAmp d g - pairAmp f d) := by
  intro a b
  obtain ⟨ha,hb,hf',hg'⟩ : Amplitude a ∧ Amplitude b ∧
      a + conj Complex.I • b = f ∧ a + Complex.I • b = g := line_labels hf hg
  have hp : pairAmp d g - pairAmp f d =
      (pairAmp d a - pairAmp a d) + Complex.I * (pairAmp d b - pairAmp b d) := by
    rw [← hf', ← hg', pair_add_right ha (amplitude_smul _ hb) hd,
      pair_add_left ha (amplitude_smul _ hb) hd, pair_smul_right Complex.I d b,
      pair_smul_left (conj Complex.I) b d, Complex.conj_I, map_neg, Complex.conj_I, neg_neg]
    ring
  rw [hp, pair_skew a d, pair_skew b d, scalar]
  linear_combination (2 * ((pairAmp a d).im : ℂ) +
    Complex.I * (2 * ((pairAmp b d).im : ℂ))) * Complex.I_sq

end QG.Scalar.Measurements.Laboratory.ProbeTerm
