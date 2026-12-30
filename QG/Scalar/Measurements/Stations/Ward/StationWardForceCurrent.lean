import QG.Scalar.Measurements.Stations.Rays.StationCapCurrent

/-! The summed forced wave current on the closed physical triangle. -/

noncomputable section

open Set QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

set_option autoImplicit false

theorem stationWardForceCurrent {ι : Type} [Fintype ι] {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (W k G : ℝ × ℝ → ℝ) (Y : ι → ℝ × ℝ → ℝ)
    (hk : ContinuousOn k (seedMasterGraphTriangle 1 b))
    (hw : ∀ p ∈ seedMasterGraphTriangle 1 b, 0 < p.2 →
      k p = p.2^2 * W p ∧ ContDiffAt ℝ 1 W p ∧ 1 ≤ W p ∧ |angularSliceDeriv W p| ≤ C*W p)
    (hy : ∀ i, ∀ p ∈ seedMasterGraphTriangle 1 b, 0 < p.2 → ContDiffAt ℝ 2 (Y i) p)
    (ha : ∀ i, ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 (Y i) (t,0) ∧ Y i (t,0) = 0)
    (hr : ∀ p ∈ seedMasterGraphTriangle 1 b, 0 < p.2 →
      (∑ i, (stationWaveResidual W (Y i) p)^2) ≤
        C * (∑ i, stationWaveDensity W (Y i) p) + 2*G p) :
    let E := fun p => ∑ i, stationWaveDensity W (Y i) p
    let F := fun p => ∑ i, stationWaveFlux (Y i) p
    ∃ E₀ F₀ : ℝ × ℝ → ℝ, ContinuousOn E₀ (seedMasterGraphTriangle 1 b) ∧
      ContinuousOn F₀ (seedMasterGraphTriangle 1 b) ∧
      (∀ t ∈ Icc 0 b, F₀ (t,0) = 0) ∧
      (∀ p ∈ seedMasterGraphTriangle 1 b, 0 < p.2 → E₀ p = E p ∧ F₀ p = F p) ∧
      (∀ p ∈ seedMasterGraphTriangle 1 b, 0 < p.2 → ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p) ∧
      (∀ p ∈ seedMasterGraphTriangle 1 b, 0 < p.2 →
        (∑ i, ((Y i p)^2 + (angularSliceDeriv (Y i) p)^2)) ≤ E p) ∧
      ∀ p ∈ seedMasterGraphTriangle 1 b, 0 < p.2 →
        -((2*C+1)*E p + 2*G p) ≤ angularSliceDeriv E p + radialSliceDeriv F p := by
  intro E F
  let S := seedMasterGraphTriangle 1 b
  have hFirst (i : ι) (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 1 (Y i) p := by
    rcases hp.1.1.eq_or_lt with hAxis | hPos
    · obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
      have hEq : p = (p.1,0) := Prod.ext rfl hAxis.symm
      rw [hEq]
      exact (ha i p.1 ⟨ht, by linarith only [htx, hAxis]⟩).1
    · exact (hy i p hp hPos).of_le (by norm_num)
  have hExt (i : ι) := stationWaveAxis hb W (Y i) k hk
    (fun p hp hPos => (hw p hp hPos).1) (hFirst i) (fun t ht => (ha i t ht).2)
  choose E₀ F₀ hE₀ hF₀ hFlux₀ hMatch using hExt
  have hCurrent (p : ℝ × ℝ) (hp : p ∈ S) (hPos : 0 < p.2) (i : ι) :=
    stationWaveCurrent (hw p hp hPos).2.1 (hy i p hp hPos)
  refine ⟨fun p => ∑ i, E₀ i p, fun p => ∑ i, F₀ i p,
    continuousOn_finsetSum _ (fun i _ => hE₀ i),
    continuousOn_finsetSum _ (fun i _ => hF₀ i), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [show ∀ i, F₀ i (t,0) = 0 from fun i => hFlux₀ i t ht, Finset.sum_const_zero]
  · intro p hp hPos
    exact ⟨Finset.sum_congr rfl fun i _ => (hMatch i p hp hPos).1,
      Finset.sum_congr rfl fun i _ => (hMatch i p hp hPos).2⟩
  · intro p hp hPos
    exact ⟨ContDiffAt.sum fun i _ => (hCurrent p hp hPos i).1,
      ContDiffAt.sum fun i _ => (hCurrent p hp hPos i).2.1⟩
  · intro p hp hPos
    exact Finset.sum_le_sum fun i _ => by
      rw [stationWaveDensity]
      have hValue := mul_le_mul_of_nonneg_right (hw p hp hPos).2.2.1 (sq_nonneg (Y i p))
      rw [one_mul] at hValue
      linarith only [hValue, sq_nonneg (radialSliceDeriv (Y i) p)]
  · intro p hp hPos
    have hSumE : angularSliceDeriv E p =
        ∑ i, angularSliceDeriv (stationWaveDensity W (Y i)) p :=
      (HasDerivAt.fun_sum fun i _ =>
        seedUpper_sliceU (hCurrent p hp hPos i).1.differentiableAt_one).deriv
    have hSumF : radialSliceDeriv F p = ∑ i, radialSliceDeriv (stationWaveFlux (Y i)) p :=
      (HasDerivAt.fun_sum fun i _ =>
        seedUpper_sliceR (hCurrent p hp hPos i).2.1.differentiableAt_one).deriv
    obtain ⟨_, hW, hWOne, hWDeriv⟩ := hw p hp hPos
    have hBound : |angularSliceDeriv E p + radialSliceDeriv F p| ≤ (2*C+1)*E p + 2*G p := by
      rw [hSumE, hSumF, ← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ i, |angularSliceDeriv (stationWaveDensity W (Y i)) p +
            radialSliceDeriv (stationWaveFlux (Y i)) p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ((C+1) * stationWaveDensity W (Y i) p + (stationWaveResidual W (Y i) p)^2) :=
          Finset.sum_le_sum fun i _ =>
            stationWaveCurrent_bound hW (hy i p hp hPos) hC (zero_le_one.trans hWOne) hWDeriv
        _ = (C+1) * E p + ∑ i, (stationWaveResidual W (Y i) p)^2 := by
          simp only [E, Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (C+1) * E p + (C * E p + 2*G p) := add_le_add le_rfl (hr p hp hPos)
        _ = _ := by ring
    exact (abs_le.mp hBound).1

end QG.Scalar.Measurements.Stations
