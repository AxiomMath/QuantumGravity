import QG.Scalar.Measurements.Stations.Rays.StationRayRaise
import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent

/-! Raising the angular degree preserves the regular wave equation and relates its ray traces. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radial_angular_comm from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceU seedUpper_sliceR
  from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false

private theorem stationRayStep_trace {F : ℝ × ℝ → ℝ} (d r : ℝ)
    (hF : DifferentiableAt ℝ F (d-r,r)) :
    deriv (fun s => F (d-s,s)) r = radialSliceDeriv F (d-r,r) - angularSliceDeriv F (d-r,r) := by
  have hLine : HasDerivAt (fun s : ℝ => (d-s,s)) ((-1:ℝ),(1:ℝ)) r :=
    ((hasDerivAt_id' r).const_sub d).prodMk (hasDerivAt_id' r)
  have hRead : deriv (fun s => F (d-s,s)) r = fderiv ℝ F (d-r,r) ((-1:ℝ),1) :=
    (hF.hasFDerivAt.comp_hasDerivAt_of_eq r hLine rfl).deriv
  have hDirection : ((-1,1) : ℝ × ℝ) = (0,1) - (1,0) := by ext <;> norm_num
  rw [hRead, hDirection, map_sub, ← radialSliceDeriv_eq hF, ← angularSliceDeriv_eq hF]

theorem stationRayStep (n : ℕ) {Z : ℝ × ℝ → ℝ}
    (hZ : ContDiff ℝ ∞ Z) (hz : ∀ t, Z (t,0) = 0)
    (he : ∀ t r : ℝ, 0 < r → stationWaveResidual
      (fun p => (n:ℝ)*(n+1)/p.2^2) Z (t,r) = 0) :
    ∃ Y : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Y ∧ (∀ t, Y (t,0) = 0) ∧
      (∀ t r : ℝ, 0 < r → stationWaveResidual
        (fun p => ((n:ℝ)+1)*(n+2)/p.2^2) Y (t,r) = 0) ∧
      (∀ t r : ℝ, 0 < r →
        radialSliceDeriv Y (t,r) + ((n:ℝ)+1)*(Y (t,r)/r) = -angularSliceDeriv Z (t,r) ∧
        angularSliceDeriv Y (t,r) = -radialSliceDeriv Z (t,r) + ((n:ℝ)+1)*(Z (t,r)/r)) ∧
      ∀ d r : ℝ, 0 < r → deriv (fun s => Z (d-s,s)) r - deriv (fun s => Y (d-s,s)) r =
        ((n:ℝ)+1)*((Z (d-r,r) + Y (d-r,r))/r) := by
  let m : ℝ := (n:ℝ)+1
  have hCoefficient : (↑(n+1) : ℝ) * ((↑(n+1) : ℝ)-1) = (n:ℝ)*(n+1) := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    ring
  obtain ⟨Y, hY, hy, hRaised⟩ := stationRayRaise (k := n+1) (Nat.succ_pos n) hZ hz
    (fun t r hr => by simpa only [hCoefficient] using he t r hr)
  have hFirst (t r : ℝ) (hr : 0 < r) :
      radialSliceDeriv Y (t,r) + m*(Y (t,r)/r) = -angularSliceDeriv Z (t,r) ∧
      angularSliceDeriv Y (t,r) = -radialSliceDeriv Z (t,r) + m*(Z (t,r)/r) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using hRaised t r hr
  refine ⟨Y, hY, hy, ?_, hFirst, ?_⟩
  · intro t r hr
    have hZs := seedUpper_sliceSmooth isOpen_univ hZ.contDiffOn
    have hYs := seedUpper_sliceSmooth isOpen_univ hY.contDiffOn
    have hZt := seedUpper_sliceU (hZ.differentiable (by simp) (t,r))
    have hYr := seedUpper_sliceR (hY.differentiable (by simp) (t,r))
    have hZrt := seedUpper_sliceU ((contDiffOn_univ.mp hZs.2).differentiable (by simp) (t,r))
    have hZtr := seedUpper_sliceR ((contDiffOn_univ.mp hZs.1).differentiable (by simp) (t,r))
    have hYtt := seedUpper_sliceU ((contDiffOn_univ.mp hYs.1).differentiable (by simp) (t,r))
    have hYrr := seedUpper_sliceR ((contDiffOn_univ.mp hYs.2).differentiable (by simp) (t,r))
    have hTimeRhs := hZrt.fun_neg.fun_add ((hZt.div_const r).const_mul m)
    have hTime := hYtt.unique (hTimeRhs.congr_of_eventuallyEq
      (Eventually.of_forall fun u => (hFirst u r hr).2))
    have hSpaceLhs := hYrr.fun_add ((hYr.fun_div (hasDerivAt_id' r) hr.ne').const_mul m)
    have hPositive : ∀ᶠ s in 𝓝 r, 0 < s := Ioi_mem_nhds hr
    have hSpace := (hSpaceLhs.congr_of_eventuallyEq
      (hPositive.mono fun s hs => (hFirst t s hs).1.symm)).unique hZtr.fun_neg
    have hZ₂ : ContDiff ℝ 2 Z := hZ.of_le (by simp)
    have hMixed : radialSliceDeriv (angularSliceDeriv Z) (t,r) =
        angularSliceDeriv (radialSliceDeriv Z) (t,r) :=
      radial_angular_comm hZ₂.contDiffAt
    change angularSliceDeriv (angularSliceDeriv Y) (t,r) =
      -angularSliceDeriv (radialSliceDeriv Z) (t,r) + m*(angularSliceDeriv Z (t,r)/r) at hTime
    change radialSliceDeriv (radialSliceDeriv Y) (t,r) +
      m*((radialSliceDeriv Y (t,r)*r - Y (t,r)*1)/r^2) =
        -radialSliceDeriv (angularSliceDeriv Z) (t,r) at hSpace
    rw [hMixed, mul_one] at hSpace
    have hSum : angularSliceDeriv Z (t,r) + radialSliceDeriv Y (t,r) = -m*(Y (t,r)/r) := by
      linear_combination (hFirst t r hr).1
    have hWave : angularSliceDeriv (angularSliceDeriv Y) (t,r) -
        radialSliceDeriv (radialSliceDeriv Y) (t,r) = -(m*(m+1)/r^2 * Y (t,r)) := by
      calc
        _ = m*(angularSliceDeriv Z (t,r)/r) +
            m*((radialSliceDeriv Y (t,r)*r - Y (t,r))/r^2) := by
          linear_combination hTime - hSpace
        _ = m*((angularSliceDeriv Z (t,r) + radialSliceDeriv Y (t,r))/r) -
            m*Y (t,r)/r^2 := by
          field_simp [hr.ne']
          ring
        _ = _ := by
          rw [hSum]
          field_simp [hr.ne']
          ring
    have hNext : m+1 = (n:ℝ)+2 := by dsimp [m]; ring
    rw [hNext] at hWave
    unfold stationWaveResidual
    rw [hWave, neg_add_cancel]
  · intro d r hr
    rw [stationRayStep_trace d r (hZ.differentiable (by simp) (d-r,r)),
      stationRayStep_trace d r (hY.differentiable (by simp) (d-r,r))]
    change _ = m*((Z (d-r,r) + Y (d-r,r))/r)
    rw [add_div]
    linear_combination (hFirst (d-r) r hr).2 - (hFirst (d-r) r hr).1

end QG.Scalar.Measurements.Stations
