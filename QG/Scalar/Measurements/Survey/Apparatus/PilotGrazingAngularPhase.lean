import QG.Scalar.Measurements.Survey.Apparatus.PilotSelectedReciprocalNarrowFrame
import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTTIdentity

/-! Rotation derivatives of the actual scalar phase before applying the compact TT map. -/

noncomputable section
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
open private carrierPhase_partial carrierPhase_smooth chart_partial from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem phase_smooth (ξ : Space3) : ContDiff ℝ ∞ (grazingCarrierPhase ξ) := by
  simpa using carrierPhase_smooth 0 ξ 1

private theorem grazingD_phase (ξ : Space3) (i : Axis) (x : Space3) :
    grazingD i (grazingCarrierPhase ξ) x =
      grazingCarrierPhase ξ x * (Complex.I * (ξ i : ℂ)) := by
  simpa [grazingD] using carrierPhase_partial 0 ξ x 1 i

def grazingAngularPhaseCoefficient (ξ : Space3) (i : Axis) (x : Space3) : ℂ :=
  Complex.I * (grazingCross x ξ i : ℂ)

@[fun_prop] theorem grazingAngularPhaseCoefficient_smooth (ξ : Space3) (i : Axis) :
    ContDiff ℝ ∞ (grazingAngularPhaseCoefficient ξ i) := by
  unfold grazingAngularPhaseCoefficient
  simp only [grazingCross_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  exact contDiff_const.mul
    (ContDiff.sum fun j _ => (grazingCrossCoefficient_smooth i j).mul contDiff_const)

/-- One rotation derivative after removing the same physical plane
wave used in the literal compact bank. -/
theorem grazingAngular_phase (ξ : Space3) (i : Axis) :
    grazingAngular i (grazingCarrierPhase ξ) =
      fun x => grazingCarrierPhase ξ x * grazingAngularPhaseCoefficient ξ i x := by
  funext x
  simp only [grazingAngular, grazingD_phase, grazingAngularPhaseCoefficient,
    grazingCross_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

def grazingAngularConjugate (ξ : Space3) (i : Axis) (f : Space3 → ℂ) (x : Space3) : ℂ :=
  grazingAngular i f x + grazingAngularPhaseCoefficient ξ i x * f x

@[fun_prop] theorem grazingAngularConjugate_smooth {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (ξ : Space3) (i : Axis) :
    ContDiff ℝ ∞ (grazingAngularConjugate ξ i f) :=
  (grazingAngular_smooth hf i).add ((grazingAngularPhaseCoefficient_smooth ξ i).mul hf)

theorem grazingAngular_mul_phase {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (ξ : Space3) (i : Axis) :
    grazingAngular i (fun x => grazingCarrierPhase ξ x * f x) =
      fun x => grazingCarrierPhase ξ x * grazingAngularConjugate ξ i f x := by
  rw [grazingAngular_mul i (phase_smooth ξ) hf, grazingAngular_phase ξ i]
  funext x
  unfold grazingAngularConjugate
  ring

/-- The centered scalar angular operator whose eigenvalue on the
degree-l spherical coefficients is l(l+1) minus the chosen center. -/
def grazingAngularCentered (center : ℝ) (f : Space3 → ℂ) (x : Space3) : ℂ :=
  -(∑ i : Axis, grazingAngular i (grazingAngular i f) x) - (center : ℂ) * f x

@[fun_prop] theorem grazingAngularCentered_smooth {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (center : ℝ) : ContDiff ℝ ∞ (grazingAngularCentered center f) :=
  (ContDiff.sum fun i _ => grazingAngular_smooth (grazingAngular_smooth hf i) i).neg.sub
    (contDiff_const.mul hf)

private theorem grazingAngularConjugate_sq {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (ξ : Space3) (i : Axis) (x : Space3) :
    grazingAngularConjugate ξ i (grazingAngularConjugate ξ i f) x =
      grazingAngular i (grazingAngular i f) x +
        2 * grazingAngularPhaseCoefficient ξ i x * grazingAngular i f x +
        grazingAngular i (grazingAngularPhaseCoefficient ξ i) x * f x +
        (grazingAngularPhaseCoefficient ξ i x)^2 * f x := by
  unfold grazingAngularConjugate
  rw [grazingAngular_add i (grazingAngular_smooth hf i)
    ((grazingAngularPhaseCoefficient_smooth ξ i).mul hf),
    grazingAngular_mul i (grazingAngularPhaseCoefficient_smooth ξ i) hf]
  ring

private theorem grazingAngularPhaseCoefficient_sq_sum (ξ x : Space3) :
    ∑ i : Axis, (grazingAngularPhaseCoefficient ξ i x)^2 =
      -((‖grazingCross x ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [grazingAngularPhaseCoefficient, mul_pow, Complex.I_sq, neg_one_mul,
    Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_neg_distrib]

/-- The exact centered angular residual of the signed plane wave and
a smooth envelope. Its zeroth-order coefficient is the difference of
the squared local and centered angular momenta. -/
theorem grazingAngularCentered_mul_phase {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (ξ : Space3) (center : ℝ) (x : Space3) :
    grazingAngularCentered center (fun y => grazingCarrierPhase ξ y * f y) x =
      grazingCarrierPhase ξ x *
        ((((‖grazingCross x ξ‖ ^ 2 - center : ℝ) : ℂ)) * f x -
          ∑ i : Axis, (grazingAngular i (grazingAngular i f) x +
            2 * grazingAngularPhaseCoefficient ξ i x * grazingAngular i f x +
            grazingAngular i (grazingAngularPhaseCoefficient ξ i) x * f x)) := by
  unfold grazingAngularCentered
  simp_rw [grazingAngular_mul_phase hf ξ,
    grazingAngular_mul_phase (grazingAngularConjugate_smooth hf ξ _) ξ,
    grazingAngularConjugate_sq hf ξ]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, grazingAngularPhaseCoefficient_sq_sum, Complex.ofReal_sub]
  ring

/-- Each angular derivative of an envelope on the actual cube chart
costs one reciprocal side length. This formula keeps the spatial
coefficient evaluated at the physical point. -/
theorem grazingAngular_chart {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (i : Axis)
    (z y : Space3) {d : ℝ} (hd : 0 < d) :
    grazingAngular i f (z + d • y) =
      (d⁻¹ : ℝ) • (∑ j : Axis, (Null.crossMatrix (z + d • y) i j : ℂ) *
        grazingD j (fun x => f (z + d • x)) y) := by
  unfold grazingAngular
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he := chart_partial (hf.differentiable (by simp)) z y d j
  change grazingD j (fun x => f (z + d • x)) y = (d : ℂ) * grazingD j f (z + d • y) at he
  rw [he, Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hd.ne']

end QG.Scalar.Laboratory.NativePilotAdmission
