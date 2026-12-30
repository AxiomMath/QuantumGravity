import QG.Scalar.Laboratory.Newton.Flow.NewtonRemainderNeighbourhood
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledRow

/-! Dilation of the finite Taylor cutoff and its density. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private inverseShear from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private remainderCut from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The stationary dilation identity determines every Taylor coefficient on a ray. -/
theorem high_cut_dilation (c : Constants) {s : ℝ} (hs : 1 ≤ s) (N : ℕ) (z : ↥freeSpace) :
    trialTaylorCutoff (trialEinsteinPhysicalRemainder c) N
        (newtonPhaseDilation (zero_lt_one.trans_le hs) z) =
      s * trialTaylorCutoff (trialEinsteinPhysicalRemainder c) N z := by
  let R := (einsteinStationary c).radius
  have hR : 0 < R := (einsteinStationary c).positive
  have hm : 0 < c.mass := planck_pos c
  let a := (R / 6) ^ 2 / c.mass
  have ha : 0 < a := by dsimp only [a]; positivity
  have hMass : c.mass * a = (R / 6) ^ 2 := by
    dsimp only [a]
    field_simp [hm.ne']
  have hCal : 3 * Real.sqrt (c.mass * a) < (einsteinStationary c).radius := by
    rw [hMass, Real.sqrt_sq (by positivity)]
    change 3 * (R / 6) < R
    linarith only [hR]
  have hZero : inverseShear c (0 : ↥freeSpace) = 0 := by simp [inverseShear]
  have hStrong : Real.sqrt (Fintype.card Component) * ‖inverseShear c (0 : ↥freeSpace)‖ <
      Real.sqrt (c.mass * a) / 4 := by
    rw [hZero, norm_zero, mul_zero]
    positivity
  have hWeak : s * weakNorm (inverseShear c (0 : ↥freeSpace)) ^ 2 < 2 * (c.mass * a) := by
    simp only [hZero, weakNorm, map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    positivity
  have hGerm := newton_remainder_neighbourhood ha hs hCal hStrong hWeak
  let D := newtonPhaseDilation (zero_lt_one.trans_le hs)
  let F := trialEinsteinPhysicalRemainder c
  have hF : AnalyticAt ℝ F 0 := trialEinsteinPhysicalRemainder_analytic c
  have hRay : (fun t : ℝ => F (t • D z)) =ᶠ[𝓝 0] (fun t : ℝ => s * F (t • z)) := by
    have hContinuous : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
    have hCont : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using (hContinuous.continuousAt (x := (0 : ℝ))).tendsto
    filter_upwards [hCont.eventually hGerm] with t ht
    simpa only [F, D, map_smul] using ht
  have hCoeff (n : ℕ) : iteratedFDeriv ℝ n F 0 (fun _ => D z) =
      s * iteratedFDeriv ℝ n F 0 (fun _ => z) := by
    rw [← QG.Geometry.iteratedDeriv_ray hF (D z) n, ← QG.Geometry.iteratedDeriv_ray hF z n,
      hRay.iteratedDeriv_eq n, iteratedDeriv_const_mul_field]
  change trialTaylorCutoff F N (D z) = s * trialTaylorCutoff F N z
  simp only [trialTaylorCutoff, hCoeff, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- The free energy and the biased cutoff each contribute one dilation factor. -/
theorem high_density_dilation (c : Constants) {s : ℝ} (hs : 1 ≤ s) (N : ℕ) (β : ℝ)
    (z : ↥freeSpace) :
    trialEinsteinDensity c N β (newtonPhaseDilation (zero_lt_one.trans_le hs) z) =
      s ^ 2 * trialEinsteinDensity c N β z := by
  simp only [trialEinsteinDensity, remainderCut, newton_free_dilation, high_cut_dilation c hs]
  ring

end QG.Scalar.Fields
