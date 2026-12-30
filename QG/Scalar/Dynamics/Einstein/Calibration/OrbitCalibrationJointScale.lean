import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJointWeight
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! Absolute homogeneity of the joint calibration bound on the real screen space. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open Boson Fields Scattering.ParticleCalibration
open private normAmp_ae_eq normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private outer_taper_valid from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuter

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Scaling the first input multiplies every annular and taper term by the
absolute value of the real scalar. -/
theorem orbit_joint_weight_smul_left (j : ℕ) (a : ℝ) (x v : screenSpace) :
    orbitJointWeight j (a • x) v = |a| * orbitJointWeight j x v := by
  have hPair : orbitPairWeight j (a • x) v = |a| * orbitPairWeight j x v := by
    unfold orbitPairWeight orbitPairCost
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have h : weightAmp (pairTaper t) (frameRep (↑(a • x) : RealFrameAmbient)) =ᵐ[volume]
        a • weightAmp (pairTaper t) (frameRep x) := by
      filter_upwards [frameRep_smul (a : ℂ) (x : RealFrameAmbient)] with p hp
      change (pairTaper t p : ℂ) • frameRep ((a : ℂ) • (x : RealFrameAmbient)) p =
        (a : ℂ) • ((pairTaper t p : ℂ) • frameRep x p)
      rw [hp, Pi.smul_apply, smul_comm]
    rw [normAmp_ae_eq h, normAmp_real_smul a (outer_taper_valid t (screen_valid x)), mul_assoc]
  have hTaper (i : Fin 2) : |orbitTaperForm j i (a • x) v| =
      |a| * |orbitTaperForm j i x v| := by
    rw [map_smul, smul_apply, smul_eq_mul, abs_mul]
  unfold orbitJointWeight orbitTaperCross
  simp only [hPair, hTaper, mul_add]

theorem orbit_joint_weight_smul_right (j : ℕ) (a : ℝ) (x v : screenSpace) :
    orbitJointWeight j x (a • v) = |a| * orbitJointWeight j x v := by
  rw [orbit_joint_weight_symm j x (a • v), orbit_joint_weight_smul_left,
    orbit_joint_weight_symm j v x]

end QG.Scalar.Dynamics.Einstein
