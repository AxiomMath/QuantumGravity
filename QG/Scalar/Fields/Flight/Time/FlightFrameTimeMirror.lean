import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCarrier
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip

/-! Reflect an exact Gaussian-polynomial carrier to the opposite covector. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap InnerProductSpace Matrix ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Z₀" => (Complex.I • (1 : Matrix Axis Axis ℂ))

open private time_carrier_profile from QG.Scalar.Fields.Flight.Time.FlightFrameTimeCarrier
open private grazingEval_quadratic from QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEval
open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality

theorem flight_frame_time_mirror (P : Poly) :
    ∃ Q : Poly, ∀ {l : ℝ}, 1 ≤ l → ∀ y p,
      flightFrameJ (flightFrameTimeCarrier l y p P) =
        flightFrameTimeCarrier l y (-p) Q := by
  let Q := MvPolynomial.map (starRingEnd ℂ) P
  have hPoly (x : Axis → ℝ) :
      MvPolynomial.eval (fun i => (x i : ℂ)) Q =
        conj (MvPolynomial.eval (fun i => (x i : ℂ)) P) := by
    simpa only [Q, Function.comp_def, Complex.conj_ofReal] using
      (MvPolynomial.map_eval (starRingEnd ℂ) (fun i => (x i : ℂ)) P).symm
  have hWidth : (Z₀ : Matrix Axis Axis ℂ).map (fun z => -conj z) = Z₀ := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.smul_apply, hij, smul_eq_mul]
  have hQuadratic (x : Axis → ℝ) :
      MvPolynomial.eval (fun i => (x i : ℂ)) (pilotGrazingQuadratic Z₀ 1) =
        -conj (MvPolynomial.eval (fun i => (x i : ℂ)) (pilotGrazingQuadratic Z₀ 1)) := by
    have he : MvPolynomial.eval (fun i => (x i : ℂ))
        (pilotGrazingQuadratic (Matrix.map Z₀ fun z => -conj z) 1) =
          -conj (MvPolynomial.eval (fun i => (x i : ℂ)) (pilotGrazingQuadratic Z₀ 1)) := by
      simp [grazingEval_quadratic, Matrix.map_apply, Finset.sum_neg_distrib, mul_neg, map_ofNat]
    simpa only [hWidth] using he
  have hEval (x : Axis → ℝ) :
      pilotGrazingEval Z₀ Q x = conj (pilotGrazingEval Z₀ P x) := by
    rw [pilotGrazingEval, pilotGrazingEval, hPoly, map_mul, ← Complex.exp_conj, map_mul,
      Complex.conj_I, neg_mul, ← mul_neg, ← hQuadratic]
  have hPhase (ξ x : Space3) :
      grazingCarrierPhase (-ξ) x = conj (grazingCarrierPhase ξ x) := by
    simp only [grazingCarrierPhase, inner_neg_left, Complex.ofReal_neg, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul]
  refine ⟨Q, ?_⟩
  intro l hl y p
  have hl' : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨f, hf⟩ := time_carrier_profile hl' y p P
  let g : Env := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f
  have hg (x : Space3) :
      g x = pilotGrazingWave l y (l^2 • (-p)) (pilotGrazingEval Z₀ Q) x := by
    change conj (f x) = _
    rw [hf]
    simp only [pilotGrazingWave, smul_neg, hPhase, hEval, map_mul, Complex.conj_ofReal]
  have hFourier (k : Space3) :
      conj (faceFlatComplexFourier f (-k)) = faceFlatComplexFourier g k := by
    rw [faceFlatComplexFourier_apply, faceFlatComplexFourier_apply,
      map_mul, Complex.conj_ofReal, ← integral_conj]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun x => by
      change _ = Complex.exp (-Complex.I * ⟪k,x⟫_ℝ) * conj (f x)
      simp only [inner_neg_left, Complex.ofReal_neg, map_mul, ← Complex.exp_conj,
        Complex.conj_I, Complex.conj_ofReal, neg_neg, mul_neg, neg_mul]
  rw [flight_frame_time_carrier hl' hf, flight_frame_time_carrier hl' hg]
  apply Lp.ext
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  filter_upwards [flight_frame_J.1.1 ((faceFlatComplexFourier f).toLp 2 volume),
    hNeg.ae ((faceFlatComplexFourier f).coeFn_toLp 2 volume),
    (faceFlatComplexFourier g).coeFn_toLp 2 volume] with k hJ hF hG
  change ((faceFlatComplexFourier f).toLp 2 volume) (-k) = faceFlatComplexFourier f (-k) at hF
  rw [hJ, hF, hG, hFourier]

end QG.Scalar.Fields
