import QG.Scalar.Fields.Newton.Readings.HighAdditiveHessian
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadDifferential
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadPhase

/-! The free part of the physical Hessian and its clock primitive. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The unrestricted free-energy displacement identity on every
weighted direction of the broad Hessian. -/
theorem HighFreeHessian.high_free_hessian (c : Constants) :
    BroadHessianAt c (fun v => Complex.I • weightAmp (fun k => c.hbar * ‖k‖) v.val)
      (highFreeEnergy c) := by
  intro v hv
  exact QG.Scalar.Fields.high_free_hessian c v.property hv

/-- A continuous rate on the signed time segment has a primitive with
ordinary derivatives at both endpoints and value zero at time zero. -/
theorem high_free_primitive {t : ℝ} {r : ℝ → ℝ} (hr : ContinuousOn r (uIcc 0 t)) :
    ∃ p : ℝ → ℝ, p 0 = 0 ∧ ∀ s ∈ uIcc 0 t, HasDerivAt p (r s) s := by
  have hPair : pairAmp (0 : Amp) 0 = 0 := by
    rw [← ampLp_inner zero_amplitude zero_amplitude, ampLp_zero, inner_zero_left]
  simpa only [hPair, Complex.zero_im, sub_zero] using
    (broad_phase (f := fun _ => (0 : Amp)) (g := fun _ => (0 : Amp)) t hr
      (fun _ _ => zero_amplitude) (fun _ _ => zero_amplitude)
      continuousOn_const continuousOn_const)

end QG.Scalar.Fields
