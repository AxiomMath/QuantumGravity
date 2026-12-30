import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDiagonal

/-! The four-slot diagonal before and after multiplication by
the squared cutoff. The order of the two variations is explicit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

def orbitPower (T : E [×n]→L[ℝ] V) : E → V := orbitDiagonal (fun _ => T)

theorem orbit_power_smooth (T : E [×n]→L[ℝ] V) : ContDiff ℝ ∞ (orbitPower T) :=
  orbit_diagonal_smooth contDiff_const

theorem orbit_power_first (T : E [×n]→L[ℝ] V) (x v : E) :
    fderiv ℝ (orbitPower T) x v = ∑ i, T (orbitSlot x i v) := by
  simpa only [orbitPower,fderiv_const_apply,zero_apply,zero_add] using
    orbit_diagonal_first (F := fun _ => T) contDiff_const x v

theorem orbit_power_second (T : E [×n]→L[ℝ] V) (x v w : E) :
    fderiv ℝ (fderiv ℝ (orbitPower T)) x w v =
      ∑ i : Fin n, ∑ k : Fin n, if k = i then 0 else T (Function.update (orbitSlot x i v) k w) := by
  simpa only [orbitPower,fderiv_fun_const,fderiv_zero,Pi.zero_apply,zero_apply,
    Finset.sum_const_zero,zero_add] using
    orbit_diagonal_second (F := fun _ => T) contDiff_const x v w

variable {r : E → ℝ} {g : E → V}

theorem orbit_smul_first (hr : ContDiff ℝ ∞ r) (hg : ContDiff ℝ ∞ g) (x v : E) :
    fderiv ℝ (r • g) x v = r x • fderiv ℝ g x v + fderiv ℝ r x v • g x := by
  rw [fderiv_smul (hr.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]

theorem orbit_smul_second (hr : ContDiff ℝ ∞ r) (hg : ContDiff ℝ ∞ g) (x v w : E) :
    fderiv ℝ (fderiv ℝ (r • g)) x w v =
      (r x • fderiv ℝ (fderiv ℝ g) x w v + fderiv ℝ r x w • fderiv ℝ g x v) +
      (fderiv ℝ r x v • fderiv ℝ g x w + fderiv ℝ (fderiv ℝ r) x w v • g x) := by
  let a (y : E) := fderiv ℝ r y v
  let b (y : E) := fderiv ℝ g y v
  have ha : ContDiff ℝ ∞ a := (hr.fderiv_right (by simp)).clm_apply contDiff_const
  have hb : ContDiff ℝ ∞ b := (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have he : (fun y => fderiv ℝ (r • g) y v) = r • b + a • g :=
    funext (fun y => orbit_smul_first hr hg y v)
  rw [← orbit_second_apply (hr.smul hg),he,
    fderiv_add ((hr.smul hb).differentiable (by simp) x) ((ha.smul hg).differentiable (by simp) x),
    add_apply,orbit_smul_first hr hb,orbit_smul_first ha hg]
  dsimp only [a,b]
  rw [orbit_second_apply hr,orbit_second_apply hg]

end QG.Scalar.Dynamics.Einstein
