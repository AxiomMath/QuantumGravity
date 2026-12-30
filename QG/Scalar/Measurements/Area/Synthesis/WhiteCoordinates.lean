import QG.Boson.White

/-! The two real frame coordinates of an ordinary amplitude. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

private def realPart (f : Amp) : Amp :=
  (1 / 2 : ℂ) • (rotateScalar f + realMate (rotateScalar f))

private def imagPart (f : Amp) : Amp :=
  (-Complex.I / 2) • (rotateScalar f + (-1 : ℂ) • realMate (rotateScalar f))

private theorem realPart_real {f : Amp} (hf : Amplitude f) : RealSection (realPart f) := by
  have hw := rotate_valid hf
  refine ⟨amplitude_smul _ (amplitude_add hw (mate_valid hw)), Eventually.of_forall ?_⟩
  intro k
  have hc : conj (1 / 2 : ℂ) = 1 / 2 := by simp [div_eq_mul_inv, map_ofNat (starRingEnd ℂ) 2]
  rw [realPart, mate_smul_apply, mate_add_apply, mate_involutive (rotateScalar f), hc,
    add_comm (realMate (rotateScalar f))]

private theorem imagPart_real {f : Amp} (hf : Amplitude f) : RealSection (imagPart f) := by
  have hw := rotate_valid hf
  refine ⟨amplitude_smul _ (amplitude_add hw (amplitude_smul _ (mate_valid hw))),
    Eventually.of_forall ?_⟩
  intro k
  have hc : conj (-Complex.I / 2) = Complex.I / 2 := by simp [div_eq_mul_inv, map_ofNat (starRingEnd ℂ) 2]
  rw [imagPart, mate_smul_apply, mate_add_apply, mate_smul_apply,
    mate_involutive (rotateScalar f), hc, map_neg, map_one]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The real frame coordinate of a complex amplitude after scalar rotation. -/
def whiteReal (f : Amp) (hf : Amplitude f) : realFrameSpace :=
  realFrameOfAmp (realPart f) (realPart_real hf)

/-- The imaginary frame coordinate of a complex amplitude after scalar rotation. -/
def whiteImag (f : Amp) (hf : Amplitude f) : realFrameSpace :=
  realFrameOfAmp (imagPart f) (imagPart_real hf)

theorem whiteCoordinates_decompose {f : Amp} (hf : Amplitude f) :
    f =ᵐ[volume] configuration (whiteReal f hf) + Complex.I • configuration (whiteImag f hf) := by
  have hre : configuration (whiteReal f hf) =ᵐ[volume] undoScalar (realPart f) :=
    undo_congr (realFrameOfAmp_rep _ _)
  have him : configuration (whiteImag f hf) =ᵐ[volume] undoScalar (imagPart f) :=
    undo_congr (realFrameOfAmp_rep _ _)
  refine ((hre.add (him.const_smul Complex.I)).trans (EventuallyEq.of_eq ?_)).symm
  rw [← undo_smul, ← undo_add]
  refine (congrArg undoScalar ?_).trans (undo_rotate f)
  funext k i
  simp only [realPart, imagPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(rotateScalar f k i - realMate (rotateScalar f) k i) / 2) * Complex.I_sq

private theorem configuration_pair_sum (u v : realFrameSpace) :
    pairAmp (configuration u + Complex.I • configuration v)
      (configuration u + Complex.I • configuration v) =
        ((‖u‖^2 + ‖v‖^2 : ℝ) : ℂ) := by
  rw [pair_add_left (config_valid u) (amplitude_smul _ (config_valid v))
    (amplitude_add (config_valid u) (amplitude_smul _ (config_valid v))),
    pair_smul_left, pair_add_right (config_valid u) (amplitude_smul _ (config_valid v)) (config_valid u),
    pair_add_right (config_valid u) (amplitude_smul _ (config_valid v)) (config_valid v),
    pair_smul_right, pair_smul_right, config_pair, config_pair, config_pair, config_pair,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v, Complex.conj_I]
  push_cast
  linear_combination -((‖v‖ : ℂ)^2) * Complex.I_sq

theorem whiteCoordinates_norm_sq {f : Amp} (hf : Amplitude f) :
    normAmp f ^ 2 = ‖whiteReal f hf‖ ^ 2 + ‖whiteImag f hf‖ ^ 2 := by
  have he := whiteCoordinates_decompose hf
  have hPair := realFrame_pair_congr he he
  rw [pair_norm_sq hf, configuration_pair_sum, ← Complex.ofReal_pow] at hPair
  exact Complex.ofReal_injective hPair

/-- The quadratic coefficient of the ordinary white coherent generating function. -/
def whiteCovariance (u v : realFrameSpace) (r : ℝ) : ℂ :=
  -((‖u‖ : ℂ)^2 - (‖v‖ : ℂ)^2 + 2 * Complex.I * (⟪u,v⟫_ℝ : ℂ)) / (r : ℂ)^2

theorem whiteCovariance_bound {f : Amp} (hf : Amplitude f) {r : ℝ}
    (hr : 0 ≤ r) (hfr : normAmp f ≤ r) :
    ‖whiteCovariance (whiteReal f hf) (whiteImag f hf) r‖ ≤ 1 := by
  let u := whiteReal f hf
  let v := whiteImag f hf
  let c : ℂ := (‖u‖ : ℂ)^2 - (‖v‖ : ℂ)^2 + 2 * Complex.I * (⟪u,v⟫_ℝ : ℂ)
  have hCS := abs_real_inner_le_norm u v
  have hCS₂ := pow_le_pow_left₀ (abs_nonneg _) hCS 2
  rw [sq_abs, mul_pow] at hCS₂
  have hc : ‖c‖ ^ 2 = (‖u‖^2 - ‖v‖^2)^2 + 4 * ⟪u,v⟫_ℝ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [c, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    norm_num
    ring
  have hc' : ‖c‖ ≤ ‖u‖^2 + ‖v‖^2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hc]
    nlinarith only [hCS₂]
  have hfr' : normAmp f ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfr 2
  rw [whiteCoordinates_norm_sq hf] at hfr'
  change ‖-c / (r : ℂ)^2‖ ≤ 1
  rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  rcases eq_or_lt_of_le hr with rfl | hr'
  · simp
  · apply (div_le_iff₀ (sq_pos_of_pos hr')).mpr
    rw [one_mul]
    exact hc'.trans hfr'

end QG.Scalar.Measurements.Area.Synthesis
