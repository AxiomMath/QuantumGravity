import QG.Scalar.Laboratory.Communication.Probes.ProbeTerm
import QG.Scalar.Laboratory.Communication.Probes.QuadraticLine

/-! The part of the diagonal depending on the coherent input.
Continue the one-particle direction separately on the two sides. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def step (X : ProbeTerm) (b : Amp) : Amp :=
  match X with
  | .ordinary _ _ => 0
  | .wick P => P.quadraticVelocity b

def velocity (X : ProbeTerm) (a b : Amp) (z : ℂ) : Amp :=
  X.direction a + z • X.step b

def scalar (X : ProbeTerm) (a b : Amp) (z : ℂ) : ℂ :=
  match X with
  | .ordinary d _ => 2 * ((pairAmp a d).im : ℂ) + z * (2 * ((pairAmp b d).im : ℂ))
  | .wick P => quadratic_amount P a b z

def coefficient (X Y : ProbeTerm) (a b : Amp) (z : ℂ) : ℂ :=
  pairAmp (X.velocity a b (conj z)) (Y.velocity a b z) + X.scalar a b z * Y.scalar a b z

theorem step_valid (X : ProbeTerm) (b : Amp) : Amplitude (X.step b) := by
  cases X with
  | ordinary _ _ => exact zero_amplitude
  | wick P => exact P.quadraticVelocity_valid b

theorem velocity_real (X : ProbeTerm) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b)
    (t : ℝ) : X.direction (a + (t : ℂ) • b) =ᵐ[volume] X.velocity a b t := by
  cases X with
  | ordinary _ _ => simp [velocity, direction, step]
  | wick P => exact quadratic_direction_real P ha hb t

theorem scalar_real (X : ProbeTerm) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b)
    (t : ℝ) : X.scalar a b t = X.amount (a + (t : ℂ) • b) := by
  cases X with
  | ordinary d hd =>
    simp only [scalar, amount, pair_add_left ha (amplitude_smul _ hb) hd, pair_smul_left,
      Complex.conj_ofReal, Complex.add_im, Complex.im_ofReal_mul]
    push_cast
    ring
  | wick P => exact quadratic_amount_real P ha hb t

theorem coefficient_real (X Y : ProbeTerm) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b)
    (t : ℝ) :
    let k := a + (t : ℂ) • b
    X.coefficient Y a b t =
      pairAmp (X.direction k) (Y.direction k) + (X.amount k : ℂ) * Y.amount k := by
  intro k
  rw [coefficient, Complex.conj_ofReal, X.scalar_real ha hb, Y.scalar_real ha hb,
    realFrame_pair_congr (X.velocity_real ha hb t) (Y.velocity_real ha hb t)]

theorem coefficient_diff (X Y : ProbeTerm) (a b : Amp) :
    Differentiable ℂ (X.coefficient Y a b) := by
  have hc (Z : ProbeTerm) : Differentiable ℂ (fun z => Z.scalar a b z) := by
    cases Z with
    | ordinary d hd =>
      simp only [scalar]
      fun_prop
    | wick P =>
      simp only [scalar, quadratic_amount]
      fun_prop
  refine Differentiable.add ?_ ((hc X).mul (hc Y))
  have h (z : ℂ) :
      pairAmp (X.velocity a b (conj z)) (Y.velocity a b z) =
        pairAmp (X.direction a) (Y.direction a) + z * pairAmp (X.direction a) (Y.step b) +
        z * (pairAmp (X.step b) (Y.direction a) + z * pairAmp (X.step b) (Y.step b)) := by
    rw [velocity, velocity, pair_add_left (X.valid a) (amplitude_smul _ (X.step_valid b))
      (amplitude_add (Y.valid a) (amplitude_smul _ (Y.step_valid b))), pair_smul_left,
      pair_add_right (Y.valid a) (amplitude_smul _ (Y.step_valid b)) (X.valid a),
      pair_add_right (Y.valid a) (amplitude_smul _ (Y.step_valid b)) (X.step_valid b),
      pair_smul_right, pair_smul_right, starRingEnd_apply, starRingEnd_apply, star_star]
  simp_rw [h]
  fun_prop

end QG.Scalar.Measurements.Laboratory.ProbeTerm
