import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPolynomialCertificate

/-! Specialization of the certified coefficient identities to the physical real parameter. -/
namespace QG.Scalar.Scattering.MixedRestBornPolynomial
open ScalarModel MixedRestBornJet RecoilArithmetic

private theorem map_diameter {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (r : K) :
    f (diameter r) = diameter (f r) := by simp [diameter]

private theorem map_denominator {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (r : K) : f (denominator r) = denominator (f r) := by
  simp [denominator, map_diameter, map_ofNat]

private theorem map_momentum {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (r : K) (a : Slots) (i : Index) :
    f (momentum r a i) = momentum (f r) a i := by
  fin_cases a <;> fin_cases i <;> simp [momentum, map_diameter, map_ofNat]

private theorem map_weight {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (r : K) (A : Subset) : f (weight r A) = weight (f r) A := by
  simp only [weight, apply_ite f, map_zero, map_neg, map_pow, map_mul, map_diameter]

private theorem map_rawMode {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (r : K) (p q : Bool) (a : Slots) :
    jetModeMap f (rawMode r p q a) = rawMode (f r) p q a := by
  cases p <;> cases q <;> fin_cases a
  all_goals
    apply Prod.ext
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [jetModeMap, rawMode, map_diameter, map_ofNat]
    · simp [jetModeMap, rawMode]

private theorem map_value {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (r h : K) (p q : Bool) :
    f (value r h p q) = value (f r) (f h) p q := by
  simp only [value, jetClearedTreeOn_eq _ slots_toFinset, map_jetClearedTree,
    map_denominator, map_one, map_ofNat, map_neg, map_sum, map_momentum,
    map_weight, map_jetMode_smul, map_rawMode]

private theorem map_target {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (r : K) (p q : Bool) :
    f (target r p q) = target (f r) p q := by
  cases p <;> cases q <;> simp [target, sign, map_denominator, map_diameter, map_ofNat]

theorem real_value_of_dense (p q : Bool) (h : value x half p q = target x p q) (r : ℝ) :
    value r (1/2) p q = target r p q := by
  let f := DensePoly.evalHom (Rat.castHom ℝ) r
  have hx : f x = r := by simp [f, x, DensePoly.eval_eq_eval₂]
  have hh : f half = 1/2 := by simp [f, half, DensePoly.eval_eq_eval₂]
  simpa only [map_value, map_target, hx, hh] using congrArg f h

end QG.Scalar.Scattering.MixedRestBornPolynomial
