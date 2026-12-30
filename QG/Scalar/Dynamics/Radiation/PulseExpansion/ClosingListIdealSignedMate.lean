import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealSignedMateJets

/-! Pointwise reality and cancellation of the signed bracket density. -/

noncomputable section

open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false

private theorem pulseLegSign_not (b : Bool) : pulseLegSign (!b) = -pulseLegSign b := by
  cases b <;> simp [pulseLegSign]

private theorem pulseMomentumRadius_neg (k : Shell 3) : momentumRadius (-k) = momentumRadius k := by
  simp [momentumRadius]

private theorem pulseModeFactor_neg (c : Constants) (k : Shell 3) :
    pulseModeFactor c (-k) = pulseModeFactor c k := by
  simp [pulseModeFactor, pulseLegScale]

private theorem pulseModeFactor_conj (c : Constants) (k : Shell 3) :
    conj (pulseModeFactor c k) = pulseModeFactor c k := by
  simp [pulseModeFactor, pulseAngular, map_prod]

private theorem pulseModeRate_mate (k : Shell 3) (b : Fin 3 → Bool) :
    pulseModeRate (-k) (fun j => !(b j)) = -pulseModeRate k b := by
  simp [pulseModeRate, pulseLegSign_not, Finset.sum_neg_distrib]

private theorem pulseModeSigns_mate (b : Fin 3 → Bool) :
    (∏ j, (pulseLegSign (!(b j)) : ℂ)) = -(∏ j, (pulseLegSign (b j) : ℂ)) := by
  simp [Fin.prod_univ_three, pulseLegSign_not]

private theorem pulseModeMixed_mate (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) :
    pulseModeMixed f (-k) (fun j => !(b j)) = conj (pulseModeMixed f k b) := by
  simp only [pulseModeMixed, Pi.neg_apply, pulseLegMode_mate, PiLp.neg_apply, neg_mul_neg,
    map_mul, map_sum, Complex.conj_ofReal]

/-- Reversing every momentum and mode sign conjugates the bracket density. -/
theorem pulseBracketMode_mate (c : Constants) (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) :
    pulseBracketMode c f (-k) (fun j => !(b j)) = conj (pulseBracketMode c f k b) := by
  unfold pulseBracketMode pulseEnergyMode pulseShearMode
  rw [pulseModeSigns_mate b]
  simp only [pulseMomentumRadius_neg, pulseModeFactor_neg, pulseModeRate_mate, pulseModeTensor_mate,
    pulseModeWhite_mate, pulseModeMixed_mate, pulseLegSign_not,
    Complex.ofReal_neg, map_add, map_mul, map_div₀, map_pow, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat, map_prod, pulseModeFactor_conj]
  ring

private theorem pulseModeRate_constant (k : Shell 3) (b : Bool) :
    pulseModeRate k (fun _ => b) = pulseLegSign b * momentumRadius k := by
  simp only [pulseModeRate, momentumRadius, Finset.mul_sum]

private theorem pulseModeSigns_constant (b : Bool) :
    (∏ _ : Fin 3, (pulseLegSign b : ℂ)) = (pulseLegSign b : ℂ) := by
  cases b <;> norm_num [pulseLegSign]

/-- The bracket has zero density for either common sign of the three legs. -/
theorem pulseBracketMode_constant (c : Constants) (f : Amp) (k : Shell 3)
    (hk : 0 < momentumRadius k) (b : Bool) :
    pulseBracketMode c f k (fun _ => b) = 0 := by
  have hr : (momentumRadius k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  unfold pulseBracketMode pulseEnergyMode pulseShearMode
  rw [pulseModeTensor_constant, pulseModeRate_constant, pulseModeSigns_constant]
  cases b <;> simp only [pulseLegSign, Bool.false_eq_true, ite_false, ite_true,
    Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_neg] <;>
    field_simp [hr] <;> ring_nf <;> simp [Complex.I_sq]

end QG.Scalar.Dynamics.Radiation
