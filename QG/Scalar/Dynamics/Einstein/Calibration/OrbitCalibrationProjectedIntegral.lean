import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjected
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationFieldPlane

/-! The projected cubic as a momentum-plane integral with the summed mask. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration Canonical.BH.RegularFlow
open private PlaneMask.symbol_measurable PlaneMask.legBound_memLp PlaneMask.symbol_bound
  from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPlaneForm

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem assigned_spinTriple_integrable {j : ℕ} (c : Constants) (s : Fin 3 → Index j)
    (a : Spins 3) {f g h : Amp} (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h) :
    Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => (assignedMask s).symbol c k a) f g h) :=
  spinTriple_integrable (a 0) (a 1) (a 2) (PlaneMask.symbol_measurable (assignedMask s) c a)
    (PlaneMask.legBound_memLp (assignedMask s) c)
    (fun k => PlaneMask.symbol_bound (assignedMask s) c k a 1) hf hg hh

private theorem projected_spinTriple_sum (c : Constants) (j : ℕ) (a : Spins 3)
    (f g h : Amp) (p : Space3 × Space3) :
    spinTriple (a 0) (a 1) (a 2)
      (fun k => ((∑ s : Fin 3 → Index j, (assignedMask s).value k : ℝ) : ℂ) *
        trialEinsteinPlaneCubic c k a) f g h p =
      ∑ s : Fin 3 → Index j,
        spinTriple (a 0) (a 1) (a 2) (fun k => (assignedMask s).symbol c k a) f g h p := by
  simp only [spinTriple, PlaneMask.symbol, Complex.ofReal_sum, Finset.sum_mul]

/-- Each spin integrand for the summed mask is integrable on any three amplitude inputs. -/
theorem orbit_projected_spinTriple_integrable (c : Constants) (j : ℕ) (a : Spins 3)
    {f g h : Amp} (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h) :
    Integrable (spinTriple (a 0) (a 1) (a 2)
      (fun k => ((∑ s : Fin 3 → Index j, (assignedMask s).value k : ℝ) : ℂ) *
        trialEinsteinPlaneCubic c k a) f g h) := by
  have hSum : Integrable (fun p => ∑ s : Fin 3 → Index j,
      spinTriple (a 0) (a 1) (a 2) (fun k => (assignedMask s).symbol c k a) f g h p) :=
    integrable_finsetSum _ fun s _ => assigned_spinTriple_integrable c s a hf hg hh
  exact hSum.congr (.of_forall fun p => (projected_spinTriple_sum c j a f g h p).symm)

/-- Gather the fixed-stage annulus assignments into one mask in the plane integral. -/
theorem orbit_projected_integral (c : Constants) (j : ℕ) (z : Fin 3 → ↥screenSpace) :
    orbitProjected c j z = (1 / (2 * Real.sqrt 2)) * (∑ a : Spins 3, ∫ p,
      spinTriple (a 0) (a 1) (a 2)
        (fun k => ((∑ s : Fin 3 → Index j, (assignedMask s).value k : ℝ) : ℂ) *
          trialEinsteinPlaneCubic c k a)
        (frameRep (shift (frameRep (z 0)))) (frameRep (shift (frameRep (z 1))))
        (frameRep (shift (frameRep (z 2)))) p).re := by
  let F (t : Fin 3) := frameRep (shift (frameRep (z t)))
  have hF (t : Fin 3) : Amplitude (F t) := (frameRep_real (shift (frameRep (z t)))).1
  simp_rw [orbit_projected_apply, PlaneMask.term_apply _ c (fun t => frameRep (z t))
    (fun t => screen_valid (z t)), Complex.ofReal_re, PlaneMask.form_apply]
  rw [← Finset.mul_sum]
  apply congrArg ((1 / (2 * Real.sqrt 2)) * ·)
  rw [← Complex.re_sum, Finset.sum_comm]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    _ = ∫ p, ∑ s : Fin 3 → Index j,
      spinTriple (a 0) (a 1) (a 2) (fun k => (assignedMask s).symbol c k a) (F 0) (F 1) (F 2) p :=
        (integral_finsetSum _ fun s _ =>
          assigned_spinTriple_integrable c s a (hF 0) (hF 1) (hF 2)).symm
    _ = _ := integral_congr_ae (.of_forall fun p =>
      (projected_spinTriple_sum c j a (F 0) (F 1) (F 2) p).symm)

end QG.Scalar.Dynamics.Einstein
