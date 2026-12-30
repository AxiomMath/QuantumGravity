import QG.Scalar.Geometry.Flow.JointCalculus
import QG.Scalar.Measurements.Stations.Cells.StationCellPhysicalSource
import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

/-! Joint finite-order regularity of the residual extended by zero in time. -/

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private hasDerivAt_zeroAfter
  from QG.Scalar.Measurements.Stations.Cells.StationCellZeroTime
open private stationWaveTime_succ' stationWaveTime_radial
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

private theorem stationCellZeroTime_contDiff {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {b : ℝ} {d : ℕ}
    (hz : ∀ j ≤ d, ∀ x, iteratedDeriv j (fun t => g (t,x)) b = 0) :
    ContDiff ℝ (↑d : WithTop ℕ∞) (stationCellZeroTime b g) := by
  have hFace (x : ℝ) : g (b,x) = 0 := by
    simpa only [iteratedDeriv_zero] using hz 0 (Nat.zero_le d) x
  induction d generalizing g with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    refine Continuous.if (fun z hzBoundary => ?_) hg.continuous continuous_const
    have he : z.1 = b := frontier_lt_subset_eq continuous_fst continuous_const hzBoundary
    change g (z.1,z.2) = 0
    rw [he]
    exact hFace z.2
  | succ d ih =>
    have hTimeSmooth : ContDiff ℝ ∞ (angularSliceDeriv g) := by
      have hEq : angularSliceDeriv g = fun p => fderiv ℝ g p (1,0) :=
        funext fun p => angularSliceDeriv_eq (hg.differentiable (by simp) p)
      rw [hEq]
      exact (hg.fderiv_right (by simp)).clm_apply contDiff_const
    have hRadialSmooth : ContDiff ℝ ∞ (radialSliceDeriv g) := by
      have hEq : radialSliceDeriv g = fun p => fderiv ℝ g p (0,1) :=
        funext fun p => radialSliceDeriv_eq (hg.differentiable (by simp) p)
      rw [hEq]
      exact (hg.fderiv_right (by simp)).clm_apply contDiff_const
    have hTimeJet (j : ℕ) (hj : j ≤ d) (x : ℝ) :
        iteratedDeriv j (fun t => angularSliceDeriv g (t,x)) b = 0 := by
      change stationWaveTime (angularSliceDeriv g) j (b,x) = 0
      rw [← stationWaveTime_succ']
      exact hz (j+1) (Nat.succ_le_succ hj) x
    have hRadialJet (j : ℕ) (hj : j ≤ d) (x : ℝ) :
        iteratedDeriv j (fun t => radialSliceDeriv g (t,x)) b = 0 := by
      change stationWaveTime (radialSliceDeriv g) j (b,x) = 0
      rw [stationWaveTime_radial j (hg.contDiffAt.of_le (by simp))]
      have hSlice : (fun r : ℝ => stationWaveTime g j (b,r)) = fun _ => 0 :=
        funext fun r => hz j (hj.trans (Nat.le_succ d)) r
      simp only [radialSliceDeriv, hSlice, deriv_const]
    have hTime := ih hTimeSmooth hTimeJet (hTimeJet 0 (Nat.zero_le d))
    have hRadial := ih hRadialSmooth hRadialJet (hRadialJet 0 (Nat.zero_le d))
    apply contDiffOn_univ.mp
    apply QG.Scalar.Geometry.Dirichlet.contDiffOn_prod_of_directions isOpen_univ
    · intro w
      refine ⟨fun p => stationCellZeroTime b (angularSliceDeriv g) p * w,
        hTime.contDiffOn.mul contDiffOn_const, ?_⟩
      rintro ⟨t,x⟩ _
      have hSlice := hg.comp (contDiff_id.prodMk (contDiff_const (c := x)))
      have hD : HasDerivAt (fun s => g (s,x)) (angularSliceDeriv g (t,x)) t :=
        (hSlice.differentiable (by simp) t).hasDerivAt
      have hZ := hasDerivAt_zeroAfter hD (hFace x) (fun ht => ht ▸ hTimeJet 0 (Nat.zero_le d) x)
      have hLine : HasDerivAt (fun h : ℝ => t + h * w) w 0 := by
        simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const w).const_add t
      simpa only [stationCellZeroTime, smul_eq_mul, Function.comp_def, mul_comm] using
        hZ.scomp_of_eq (0 : ℝ) hLine (by simp)
    · refine ⟨_, hRadial.contDiffOn, ?_⟩
      rintro ⟨t,x⟩ _
      change HasDerivAt (fun r => if t < b then g (t,r) else 0)
        (if t < b then radialSliceDeriv g (t,x) else 0) x
      by_cases ht : t < b
      · have hSlice := hg.comp ((contDiff_const (c := t)).prodMk contDiff_id)
        have hD : HasDerivAt (fun r => g (t,r)) (radialSliceDeriv g (t,x)) x :=
          (hSlice.differentiable (by simp) x).hasDerivAt
        simpa only [ite_eq_left ht] using hD
      · simpa only [ite_eq_right ht] using hasDerivAt_const x (0 : ℝ)

/-- Vanishing time jets give joint regularity across the cutoff face, also after the shear. -/
theorem stationCellZeroTime_joint {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {b : ℝ} {d : ℕ}
    (hz : ∀ j ≤ d, ∀ x, iteratedDeriv j (fun t => g (t,x)) b = 0) :
    ContDiff ℝ (↑d : WithTop ℕ∞) (stationCellZeroTime b g) ∧
    ContDiff ℝ (↑d : WithTop ℕ∞) (stationCellPhysicalSource b g) := by
  have hZero := stationCellZeroTime_contDiff hg hz
  refine ⟨hZero, ?_⟩
  exact hZero.comp ((contDiff_fst.add contDiff_snd).prodMk contDiff_snd)

end QG.Scalar.Measurements.Stations
