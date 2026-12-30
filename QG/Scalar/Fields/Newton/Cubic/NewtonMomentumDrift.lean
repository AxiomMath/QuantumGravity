import QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval

/-! Signed coordinate means under configuration drifts orthogonal to the probe. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private pair_move_weight from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval

set_option autoImplicit false

private theorem configuration_odd_weight_pair_re (d : realFrameSpace) {w : Space3 → ℝ}
    (hOdd : ∀ k, w (-k) = -w k) :
    (pairAmp (configuration d) (weightAmp w (configuration d))).re = 0 := by
  have hUndo : weightAmp w (configuration d) = undoScalar (weightAmp w (frameRep d)) := by
    funext k i
    by_cases hi : i = sc <;> simp [configuration, undoScalar, weightAmp, hi, mul_left_comm]
  have hMate : realMate (weightAmp w (frameRep d)) =ᵐ[volume]
      (-1 : ℂ) • weightAmp w (frameRep d) := by
    filter_upwards [(frameRep_real d).2] with k hk
    funext i
    have hi := congrFun hk i
    simp only [realMate] at hi
    simp only [realMate, weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
      hOdd, Complex.ofReal_neg, map_neg, hi, neg_mul, one_mul]
  have hPair := (mate_pair (frameRep d) (weightAmp w (frameRep d))).symm.trans
    (realFrame_pair_congr (frameRep_real d).2 hMate)
  rw [pair_smul_right, neg_one_mul] at hPair
  have hRe := congrArg Complex.re hPair
  rw [Complex.conj_re, Complex.neg_re] at hRe
  rw [hUndo, configuration, undo_pair]
  linarith

/-- A configuration drift orthogonal to the weighted shift leaves the
signed coordinate mean unchanged. -/
theorem newton_momentum_drift (c : Constants) (j : Fin 3) {f : Amp} (hf : Amplitude f)
    (d : realFrameSpace) (hwf : Amplitude (weightAmp (fun k : Space3 => c.hbar * k j) f))
    (hwd : Amplitude (weightAmp (fun k : Space3 => c.hbar * k j) (configuration d)))
    (horth : ⟪d, shift (Complex.I • weightAmp (fun k : Space3 => c.hbar * k j) f)⟫_ℝ = 0) :
    let w := fun k : Space3 => c.hbar * k j
    (pairAmp (f + configuration d) (weightAmp w (f + configuration d))).re =
      (pairAmp f (weightAmp w f)).re := by
  intro w
  change Amplitude (weightAmp w f) at hwf
  change Amplitude (weightAmp w (configuration d)) at hwd
  have hCross : (pairAmp (configuration d) (weightAmp w f)).re = 0 := by
    rw [shift_inner d (amplitude_smul Complex.I hwf), pair_smul_right, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at horth
    exact (mul_eq_zero.mp horth).resolve_left (by norm_num)
  have hCross' : (pairAmp f (weightAmp w (configuration d))).re = 0 := by
    rw [← pair_move_weight, ← pair_conj, Complex.conj_re]
    exact hCross
  have hDrift : (pairAmp (configuration d) (weightAmp w (configuration d))).re = 0 :=
    configuration_odd_weight_pair_re d (by intro k; simp [w, PiLp.neg_apply])
  have hAdd : weightAmp w (f + configuration d) =
      weightAmp w f + weightAmp w (configuration d) := by
    funext k
    simp only [weightAmp, Pi.add_apply, smul_add]
  rw [hAdd, pair_add_left hf (config_valid d) (amplitude_add hwf hwd),
    pair_add_right hwf hwd hf, pair_add_right hwf hwd (config_valid d)]
  simp only [Complex.add_re, hCross, hCross', hDrift, add_zero]

end QG.Scalar.Fields
