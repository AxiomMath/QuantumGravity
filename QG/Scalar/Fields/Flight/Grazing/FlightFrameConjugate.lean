import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeries

noncomputable section

open scoped ComplexConjugate Matrix

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private grazingEval_quadratic from QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEval

theorem flight_frame_conjugate (Z : Matrix (Fin 3) (Fin 3) ℂ)
    (q : ℕ → Component → MvPolynomial (Fin 3) ℂ) (hq : q 0 sc = 0) :
    ∃ (Z' : Matrix (Fin 3) (Fin 3) ℂ) (q' : ℕ → Component → MvPolynomial (Fin 3) ℂ),
      q' 0 sc = 0 ∧
      (∀ j a x, pilotGrazingEval Z' (q' j a) x = conj (pilotGrazingEval Z (q j a) x)) ∧
      ∀ l y p n a x, pilotGrazingSeries l y (-p) Z' q' n a x =
        conj (pilotGrazingSeries l y p Z q n a x) := by
  let Z' := Z.map fun z => -conj z
  let q' (j : ℕ) (a : Component) := MvPolynomial.map (starRingEnd ℂ) (q j a)
  have hPoly (P : MvPolynomial (Fin 3) ℂ) (x : Fin 3 → ℝ) :
      MvPolynomial.eval (fun i => (x i : ℂ)) (MvPolynomial.map (starRingEnd ℂ) P) =
        conj (MvPolynomial.eval (fun i => (x i : ℂ)) P) := by
    simpa only [Function.comp_def, Complex.conj_ofReal] using
      (MvPolynomial.map_eval (starRingEnd ℂ) (fun i => (x i : ℂ)) P).symm
  have hQuadratic (x : Fin 3 → ℝ) :
      MvPolynomial.eval (fun i => (x i : ℂ)) (pilotGrazingQuadratic Z' 1) =
        -conj (MvPolynomial.eval (fun i => (x i : ℂ)) (pilotGrazingQuadratic Z 1)) := by
    simp [grazingEval_quadratic, Z', Matrix.map_apply, Finset.sum_neg_distrib, mul_neg, map_ofNat]
  have hEval (j : ℕ) (a : Component) (x : Fin 3 → ℝ) :
      pilotGrazingEval Z' (q' j a) x = conj (pilotGrazingEval Z (q j a) x) := by
    simp only [pilotGrazingEval, q', hPoly, hQuadratic, map_mul, ← Complex.exp_conj,
      Complex.conj_I, mul_neg, neg_mul]
  have hCarrier (ξ x : Space3) :
      grazingCarrierPhase (-ξ) x = conj (grazingCarrierPhase ξ x) := by
    simp only [grazingCarrierPhase, inner_neg_left, Complex.ofReal_neg, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul]
  refine ⟨Z', q', by simp [q', hq], hEval, ?_⟩
  intro l y p n a x
  simp only [pilotGrazingSeries, map_sum, map_mul, map_pow, Complex.conj_ofReal, pilotGrazingWave,
    smul_neg, hCarrier, hEval]

end QG.Scalar.Fields
