import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent

/-! Finite-order time differentiation of the physical scalar wave equation. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq
  radialSliceDeriv_contDiffAt radial_angular_comm from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_radial_congr from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

def stationWaveTime (Y : ℝ × ℝ → ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv j (fun s => Y (s,p.2)) p.1

private theorem stationWaveTime_zero (Y : ℝ × ℝ → ℝ) : stationWaveTime Y 0 = Y := by
  funext p
  simp only [stationWaveTime, iteratedDeriv_zero]

private theorem stationWaveTime_succ (Y : ℝ × ℝ → ℝ) (j : ℕ) :
    stationWaveTime Y (j+1) = angularSliceDeriv (stationWaveTime Y j) := by
  funext p
  simp only [stationWaveTime, iteratedDeriv_succ, angularSliceDeriv]

private theorem stationWaveTime_succ' (Y : ℝ × ℝ → ℝ) (j : ℕ) :
    stationWaveTime Y (j+1) = stationWaveTime (angularSliceDeriv Y) j := by
  funext p
  simp only [stationWaveTime, iteratedDeriv_succ', angularSliceDeriv]

private theorem stationWaveTime_angular_regular {Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (n : ℕ)
    (hY : ContDiffAt ℝ (n+1 : ℕ) Y p) : ContDiffAt ℝ n (angularSliceDeriv Y) p := by
  have hD : ContDiffAt ℝ n (fderiv ℝ Y) p := hY.fderiv_right (by simp)
  apply (hD.clm_apply (contDiffAt_const (c := ((1,0) : ℝ × ℝ)))).congr_of_eventuallyEq
  filter_upwards [hY.eventually (by simp)] with q hq
  exact angularSliceDeriv_eq (hq.differentiableAt (by simp))

theorem stationWaveTime_regular {Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (j n : ℕ)
    (h : ContDiffAt ℝ (↑(n+j) : WithTop ℕ∞) Y p) :
    ContDiffAt ℝ (↑n : WithTop ℕ∞) (stationWaveTime Y j) p := by
  induction j generalizing n with
  | zero => simpa only [Nat.add_zero, stationWaveTime_zero] using h
  | succ j ih =>
    rw [stationWaveTime_succ]
    apply stationWaveTime_angular_regular
    exact ih (n+1) (by simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 j] using h)

private theorem stationWaveTime_radial {Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (j : ℕ)
    (hY : ContDiffAt ℝ (j+1 : ℕ) Y p) :
    stationWaveTime (radialSliceDeriv Y) j p = radialSliceDeriv (stationWaveTime Y j) p := by
  induction j generalizing p with
  | zero => rw [stationWaveTime_zero, stationWaveTime_zero]
  | succ j ih =>
    have hNear : stationWaveTime (radialSliceDeriv Y) j =ᶠ[𝓝 p]
        radialSliceDeriv (stationWaveTime Y j) := by
      filter_upwards [hY.eventually (by simp)] with q hq
      exact ih (hq.of_le (by exact_mod_cast Nat.le_succ (j+1)))
    have hSlice : Tendsto (fun s : ℝ => (s,p.2)) (𝓝 p.1) (𝓝 p) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hComm : angularSliceDeriv (stationWaveTime (radialSliceDeriv Y) j) p =
        angularSliceDeriv (radialSliceDeriv (stationWaveTime Y j)) p :=
      (hNear.comp_tendsto hSlice).deriv_eq
    rw [stationWaveTime_succ, stationWaveTime_succ, hComm]
    have hReg : ContDiffAt ℝ 2 (stationWaveTime Y j) p :=
      stationWaveTime_regular j 2 (by simpa only [Nat.add_comm 2 j, Nat.add_assoc] using hY)
    exact (radial_angular_comm hReg).symm

private theorem stationWaveTime_slice {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {j : ℕ}
    (hF : ContDiffAt ℝ j F p) : ContDiffAt ℝ j (fun s => F (s,p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private theorem stationWaveTime_mul {V Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {j : ℕ}
    (hV : ContDiffAt ℝ j V p) (hY : ContDiffAt ℝ j Y p) :
    stationWaveTime (fun q => V q * Y q) j p =
      (∑ i ∈ Finset.range j, (j.choose i:ℝ) *
        (stationWaveTime V (j-i) p * stationWaveTime Y i p)) +
      stationWaveTime V 0 p * stationWaveTime Y j p := by
  change iteratedDeriv j (fun s => V (s,p.2) * Y (s,p.2)) p.1 = _
  rw [iteratedDeriv_fun_mul (stationWaveTime_slice hV) (stationWaveTime_slice hY)]
  change (∑ i ∈ Finset.range (j+1),
    (j.choose i:ℝ) * stationWaveTime V i p * stationWaveTime Y (j-i) p) = _
  calc
    _ = ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ) *
        (stationWaveTime V (j-i) p * stationWaveTime Y i p) := by
      rw [← Finset.sum_range_reflect (fun i =>
        (j.choose i:ℝ) * stationWaveTime V i p * stationWaveTime Y (j-i) p) (j+1)]
      simp only [Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [Nat.choose_symm hi', Nat.sub_sub_self hi', mul_assoc]
    _ = _ := by rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, one_mul]

/-- The differentiated physical residual gives the source for the time jet
with the arbitrary weight `W`. -/
theorem stationWaveDerivative (W : ℝ × ℝ → ℝ) {V Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (j : ℕ)
    (hV : ContDiffAt ℝ (↑j : WithTop ℕ∞) V p)
    (hY : ContDiffAt ℝ (↑(j+2) : WithTop ℕ∞) Y p)
    (h : stationWaveTime (stationWaveResidual V Y) j p = 0) :
    stationWaveResidual W (stationWaveTime Y j) p =
      (W p - stationWaveTime V 0 p)*stationWaveTime Y j p -
        ∑ i ∈ Finset.range j, (j.choose i:ℝ) * (stationWaveTime V (j-i) p * stationWaveTime Y i p) := by
  let U := angularSliceDeriv (angularSliceDeriv Y)
  let R := radialSliceDeriv (radialSliceDeriv Y)
  have hU : ContDiffAt ℝ j U p :=
    stationWaveTime_angular_regular j (stationWaveTime_angular_regular (j+1) hY)
  have hYx : ContDiffAt ℝ (j+1 : ℕ) (radialSliceDeriv Y) p :=
    radialSliceDeriv_contDiffAt (m := j+1) hY
  have hR : ContDiffAt ℝ j R p := radialSliceDeriv_contDiffAt (m := j) hYx
  have hYj : ContDiffAt ℝ j Y p := hY.of_le (by exact_mod_cast Nat.le_add_right j 2)
  have hTime : stationWaveTime U j = angularSliceDeriv (angularSliceDeriv (stationWaveTime Y j)) := by
    simp only [U, ← stationWaveTime_succ', ← stationWaveTime_succ]
  have hRadial : stationWaveTime R j p =
      radialSliceDeriv (radialSliceDeriv (stationWaveTime Y j)) p := by
    have hNear : stationWaveTime (radialSliceDeriv Y) j =ᶠ[𝓝 p]
        radialSliceDeriv (stationWaveTime Y j) := by
      filter_upwards [hY.eventually (ENat.natCast_ne_coe_top (j+2))] with q hq
      exact stationWaveTime_radial j (hq.of_le (by exact_mod_cast Nat.le_succ (j+1)))
    dsimp only [R]
    rw [stationWaveTime_radial j hYx, seedMasterReduced_radial_congr hNear]
  have hResidual : stationWaveTime (stationWaveResidual V Y) j p =
      stationWaveTime U j p - stationWaveTime R j p +
        stationWaveTime (fun q => V q * Y q) j p := by
    change iteratedDeriv j (fun s => U (s,p.2) - R (s,p.2) + V (s,p.2)*Y (s,p.2)) p.1 = _
    have hUs := stationWaveTime_slice hU
    have hRs := stationWaveTime_slice hR
    rw [iteratedDeriv_fun_add (hUs.sub hRs)
      ((stationWaveTime_slice hV).mul (stationWaveTime_slice hYj)), iteratedDeriv_fun_sub hUs hRs]
    rfl
  rw [hResidual, hTime, hRadial, stationWaveTime_mul hV hYj] at h
  unfold stationWaveResidual
  linear_combination h

end QG.Scalar.Measurements.Stations
