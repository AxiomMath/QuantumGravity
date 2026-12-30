import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical
import QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

/-! The angular integral for a scalar time variation and its first spatial derivatives. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.NativePilotAdmission (grazingCarrierPhase)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

def flightFrameTimeAxis (i : Option Axis) (f : Function3) : Function3 :=
  match i with
  | none => f
  | some a => partialD f a

def flightFrameTimeMultiplier (i : Option Axis) (x k : Space3) : ℂ :=
  grazingCarrierPhase k x * (match i with | none => 1 | some a => (k a : ℂ) * Complex.I)

theorem flight_frame_time_multiplier (i : Option Axis) :
    Continuous (fun p : Space3 × Space3 => flightFrameTimeMultiplier i p.1 p.2) ∧
      ∀ x k, ‖flightFrameTimeMultiplier i x k‖ ≤ 1+‖k‖ := by
  have hPhase : Continuous (fun p : Space3 × Space3 => grazingCarrierPhase p.2 p.1) := by
    unfold grazingCarrierPhase
    fun_prop
  have hNorm (k x : Space3) : ‖grazingCarrierPhase k x‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  constructor
  · cases i with
    | none => simpa only [flightFrameTimeMultiplier, mul_one] using hPhase
    | some a =>
      exact hPhase.mul ((Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 _ a).comp continuous_snd)).mul continuous_const)
  · intro x k
    rw [flightFrameTimeMultiplier.eq_def, norm_mul, hNorm, one_mul]
    cases i with
    | none =>
      rw [norm_one]
      exact le_add_of_nonneg_right (norm_nonneg k)
    | some a =>
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
      exact (PiLp.norm_apply_le k a).trans (le_add_of_nonneg_left zero_le_one)

private theorem flight_frame_time_inverse_integral (d : Space3 → ℂ) (x : Space3) :
    radialAngularInverse d x =
      (radialAngularFactor : ℂ) * ∫ k, grazingCarrierPhase k x * d k := by
  rw [radialAngularInverse, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun k => ?_)
  change Complex.exp (↑(2 * Real.pi * ⟪k, (2 * Real.pi)⁻¹ • x⟫_ℝ) * Complex.I) • d k =
    grazingCarrierPhase k x * d k
  have h : 0 < 2 * Real.pi := by positivity
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  simp only [grazingCarrierPhase, smul_eq_mul, mul_comm _ Complex.I]

theorem flight_frame_time_axis {f : Function3} (hf : ContDiff ℝ ∞ f)
    {d : Space3 → ℂ} (hd : Integrable d)
    (hi : Integrable (fun k => (1+‖k‖)^11 * ‖d k‖))
    (he : ∀ x, radialAngularInverse d x = (f x : ℂ)) (i : Option Axis) (x : Space3) :
    (flightFrameTimeAxis i f x : ℂ) = (radialAngularFactor : ℂ) *
      ∫ k, flightFrameTimeMultiplier i x k * d k := by
  cases i with
  | none =>
    simpa only [flightFrameTimeAxis, flightFrameTimeMultiplier, mul_one] using
      (he x).symm.trans (flight_frame_time_inverse_integral d x)
  | some a =>
    have hMoment : Integrable (fun k : Space3 => ‖k‖ * ‖d k‖) := by
      refine hi.mono' (continuous_norm.aestronglyMeasurable.mul hd.aestronglyMeasurable.norm)
        (.of_forall fun k => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right (?_ : ‖k‖ ≤ (1 + ‖k‖)^11) (norm_nonneg _)
      calc
        ‖k‖ ≤ 1 + ‖k‖ := le_add_of_nonneg_left zero_le_one
        _ = (1 + ‖k‖)^1 := (pow_one _).symm
        _ ≤ (1 + ‖k‖)^11 :=
          pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by decide : 1 ≤ 11)
    have hDerivative := radialAngularInverse_derivWeight hd hMoment a x
    rw [funext he] at hDerivative
    have hSmooth : DifferentiableAt ℝ f x :=
      (hf.of_le (show 1 ≤ ∞ by simp)).differentiable one_ne_zero x
    have hCast :
        fderiv ℝ (fun y => (f y : ℂ)) x (axis a) = (partialD f a x : ℂ) :=
      DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hSmooth.hasFDerivAt).fderiv (axis a)
    rw [hCast] at hDerivative
    simpa only [flightFrameTimeAxis, flightFrameTimeMultiplier, derivWeight, mul_assoc] using
      hDerivative.trans (flight_frame_time_inverse_integral (derivWeight a d) x)

end QG.Scalar.Fields
