import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealFourierLegJet
import QG.Boson.FreeFlight

/-! Signed amplitude modes and their pointwise real-field normalizations. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false

/-- The sign of the phase and the momentum coordinate of each leg. -/
def pulseLegSign (b : Bool) : ℝ := if b then 1 else -1

/-- The scalar factor converting signed amplitude legs into field legs. -/
def pulseLegScale (c : Constants) (k : Space3) : ℝ :=
  Real.sqrt (c.hbar / 2) / Real.sqrt ‖k‖

/-- The original amplitude or its conjugate reflection at a given momentum. -/
def pulseLegMode (f : Amp) (k : Space3) (b : Bool) : Fibre :=
  if b then realMate f k else f k

private theorem pulseLegScale_white (c : Constants) {k : Space3} (hk : k ≠ 0) :
    ‖k‖ * pulseLegScale c k = Real.sqrt (c.hbar * ‖k‖ / 2) := by
  have hs : Real.sqrt ‖k‖ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hk)).ne'
  rw [show c.hbar * ‖k‖ / 2 = c.hbar / 2 * ‖k‖ by ring,
    Real.sqrt_mul (by positivity [c.quantum] : 0 ≤ c.hbar / 2)]
  rw [pulseLegScale, ← mul_div_assoc]
  apply (div_eq_iff hs).mpr
  rw [mul_assoc, ← pow_two, Real.sq_sqrt (norm_nonneg k), mul_comm]

private theorem pulseLegScale_amplitude (c : Constants) {k : Space3} (hk : k ≠ 0) :
    (2 : ℂ) * ‖k‖ * (pulseLegScale c k : ℂ) = Real.sqrt (2 * c.hbar * ‖k‖) := by
  have h : 2 * ‖k‖ * pulseLegScale c k = Real.sqrt (2 * c.hbar * ‖k‖) := by
    rw [mul_assoc, pulseLegScale_white c hk,
      show 2 * c.hbar * ‖k‖ = 4 * (c.hbar * ‖k‖ / 2) by ring,
      Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact_mod_cast h

private theorem pulseLegMode_amplitude_true (c : Constants) (z : Label) (k : Space3)
    (i : Component) :
    pulseLegMode (amplitude c.hbar z) k true i =
      (‖k‖ * fourierSlice z.1 k i - Complex.I * fourierSlice z.2 k i) /
        Real.sqrt (2 * c.hbar * ‖k‖) := by
  have hm (s : Slice) : conj (fourierSlice s (-k) i) = fourierSlice s k i :=
    congrFun (congrFun (fourierSlice_mate s) k) i
  simp [pulseLegMode, realMate, amplitude, hm, sub_eq_add_neg]

/-- The unsigned sum of the two modes gives the position slice. -/
theorem pulseFourierSlice_signed (c : Constants) (z : Label) {k : Space3} (hk : k ≠ 0)
    (i : Component) :
    fourierSlice z.1 k i = (pulseLegScale c k : ℂ) *
      ∑ b : Bool, pulseLegMode (amplitude c.hbar z) k b i := by
  have hd : (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity [c.quantum, norm_pos_iff.mpr hk])).ne'
  rw [Fintype.sum_bool, pulseLegMode_amplitude_true, show
    pulseLegMode (amplitude c.hbar z) k false i = amplitude c.hbar z k i by rfl]
  unfold amplitude
  rw [← add_div, ← mul_div_assoc, eq_div_iff hd, ← pulseLegScale_amplitude c hk]
  ring

/-- The signed sum of the two modes gives the momentum slice. -/
theorem pulseMomentumSlice_signed (c : Constants) (z : Label) {k : Space3} (hk : k ≠ 0)
    (i : Component) :
    fourierSlice z.2 k i = (Complex.I * ‖k‖ * (pulseLegScale c k : ℂ)) *
      ∑ b : Bool, (pulseLegSign b : ℂ) * pulseLegMode (amplitude c.hbar z) k b i := by
  have hd : (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity [c.quantum, norm_pos_iff.mpr hk])).ne'
  rw [Fintype.sum_bool, pulseLegMode_amplitude_true, show
    pulseLegMode (amplitude c.hbar z) k false i = amplitude c.hbar z k i by rfl]
  simp only [pulseLegSign, Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_one,
    Complex.ofReal_neg, one_mul, neg_one_mul, amplitude, ← neg_div, ← add_div]
  rw [← mul_div_assoc, eq_div_iff hd, ← pulseLegScale_amplitude c hk]
  symm
  calc
    _ = (-(Complex.I * Complex.I)) * (2 * ‖k‖ * (pulseLegScale c k : ℂ)) *
        fourierSlice z.2 k i := by ring
    _ = _ := by rw [← pow_two, Complex.I_sq, neg_neg, one_mul, mul_comm]

/-- The white shift on each tensor coordinate is the signed mode sum. -/
theorem pulseWhiteShift_tt_signed (c : Constants) (f : Amp) {k : Space3} (hk : k ≠ 0)
    (i j : Axis) :
    white c.hbar (shiftAmp f) k (tt i j) =
      (Complex.I * ‖k‖ * (pulseLegScale c k : ℂ)) *
        ∑ b : Bool, (pulseLegSign b : ℂ) * pulseLegMode f k b (tt i j) := by
  have hs : (‖k‖ : ℂ) * (pulseLegScale c k : ℂ) = Real.sqrt (c.hbar * ‖k‖ / 2) := by
    exact_mod_cast pulseLegScale_white c hk
  rw [mul_assoc Complex.I, hs, Fintype.sum_bool]
  simp [white, shiftAmp, rotateScalar, signAmp, undoScalar, tt, sc, realMate,
    pulseLegMode, pulseLegSign]
  ring

/-- The scalar rotation in the white shift gives the unsigned mode sum. -/
theorem pulseWhiteShift_sc_signed (c : Constants) (f : Amp) {k : Space3} (hk : k ≠ 0) :
    white c.hbar (shiftAmp f) k sc =
      (‖k‖ : ℂ) * (pulseLegScale c k : ℂ) * ∑ b : Bool, pulseLegMode f k b sc := by
  have hs : (‖k‖ : ℂ) * (pulseLegScale c k : ℂ) = Real.sqrt (c.hbar * ‖k‖ / 2) := by
    exact_mod_cast pulseLegScale_white c hk
  rw [hs, Fintype.sum_bool]
  simp [white, shiftAmp, rotateScalar, signAmp, undoScalar, realMate, pulseLegMode]
  ring_nf
  simp [Complex.I_sq]

/-- Free flight multiplies each mode by its signed phase. -/
theorem pulseLegMode_freeFlight (t : ℝ) (f : Amp) (k : Space3) (b : Bool) :
    pulseLegMode (freeFlight t f) k b =
      Complex.exp (Complex.I * (t * pulseLegSign b * ‖k‖ : ℝ)) • pulseLegMode f k b := by
  funext i
  cases b <;> simp [pulseLegMode, pulseLegSign, freeFlight, realMate, ← Complex.exp_conj]

end QG.Scalar.Dynamics.Radiation
