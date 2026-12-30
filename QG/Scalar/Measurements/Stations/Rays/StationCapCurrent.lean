import QG.Scalar.Measurements.Stations.Waves.StationWaveAxis
import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent
import QG.Scalar.Measurements.Stations.Waves.StationWaveBall

/-! Finite wave currents on the closed cone and flux through its cap. -/

noncomputable section

open Set QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private stationWaveBall_mem stationWaveBall_face from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

/-- A bound on the summed squared residuals controls the divergence of the summed current. -/
theorem stationCapCurrent {ι : Type} [Fintype ι] {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (W k : ℝ × ℝ → ℝ) (Y : ι → ℝ × ℝ → ℝ)
    (hk : ContinuousOn k (seedMasterGraphTriangle 1 R))
    (hw : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
      k p = p.2^2 * W p ∧ ContDiffAt ℝ 1 W p ∧ 1 ≤ W p ∧ |angularSliceDeriv W p| ≤ C*W p)
    (hy : ∀ i, ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → ContDiffAt ℝ 2 (Y i) p)
    (ha : ∀ i, ∀ t ∈ Icc 0 R, ContDiffAt ℝ 1 (Y i) (t,0) ∧ Y i (t,0) = 0)
    (hr : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
      ∑ i, (stationWaveResidual W (Y i) p)^2 ≤ C * ∑ i, stationWaveDensity W (Y i) p) :
    let E := fun p => ∑ i, stationWaveDensity W (Y i) p
    let F := fun p => ∑ i, stationWaveFlux (Y i) p
    ∃ E₀ F₀ : ℝ × ℝ → ℝ, ContinuousOn E₀ (seedMasterGraphTriangle 1 R) ∧
      ContinuousOn F₀ (seedMasterGraphTriangle 1 R) ∧
      (∀ t ∈ Icc 0 R, F₀ (t,0) = 0) ∧
      (∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → E₀ p = E p ∧ F₀ p = F p) ∧
      (∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p) ∧
      (∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
        |angularSliceDeriv E p + radialSliceDeriv F p| ≤ (2*C+1) * E p) ∧
      ∀ r ∈ Ioc 0 R, 0 ≤ E (R-r,r) + F (R-r,r) ∧
        E (R-r,r) + F (R-r,r) =
          ∑ i, ((deriv (fun x => Y i (R-x,x)) r)^2 + W (R-r,r)*(Y i (R-r,r))^2) := by
  intro E F
  let S := seedMasterGraphTriangle 1 R
  have hY₁ (i : ι) (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 1 (Y i) p := by
    rcases hp.1.1.eq_or_lt with he | hpos
    · obtain ⟨ht,htx⟩ := stationWaveBall_mem hp
      have heq : p = (p.1,0) := Prod.ext rfl he.symm
      rw [heq]
      exact (ha i p.1 ⟨ht,by linarith only [htx,he]⟩).1
    · exact (hy i p hp hpos).of_le (by norm_num)
  have hExt (i : ι) := stationWaveAxis hR W (Y i) k hk
    (fun p hp hpos => (hw p hp hpos).1) (hY₁ i) (fun t ht => (ha i t ht).2)
  choose E₀ F₀ hE₀ hF₀ hFlux₀ hMatch using hExt
  have hCurrent (p : ℝ × ℝ) (hp : p ∈ S) (hpos : 0 < p.2) (i : ι) :=
    stationWaveCurrent (hw p hp hpos).2.1 (hy i p hp hpos)
  refine ⟨fun p => ∑ i, E₀ i p, fun p => ∑ i, F₀ i p,
    continuousOn_finsetSum _ (fun i _ => hE₀ i),
    continuousOn_finsetSum _ (fun i _ => hF₀ i), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [show ∀ i, F₀ i (t,0) = 0 from fun i => hFlux₀ i t ht, Finset.sum_const_zero]
  · intro p hp hpos
    exact ⟨Finset.sum_congr rfl fun i _ => (hMatch i p hp hpos).1,
      Finset.sum_congr rfl fun i _ => (hMatch i p hp hpos).2⟩
  · intro p hp hpos
    exact ⟨ContDiffAt.sum fun i _ => (hCurrent p hp hpos i).1,
      ContDiffAt.sum fun i _ => (hCurrent p hp hpos i).2.1⟩
  · intro p hp hpos
    have hSumE : angularSliceDeriv E p =
        ∑ i, angularSliceDeriv (stationWaveDensity W (Y i)) p :=
      (HasDerivAt.fun_sum fun i _ =>
        seedUpper_sliceU (hCurrent p hp hpos i).1.differentiableAt_one).deriv
    have hSumF : radialSliceDeriv F p = ∑ i, radialSliceDeriv (stationWaveFlux (Y i)) p :=
      (HasDerivAt.fun_sum fun i _ =>
        seedUpper_sliceR (hCurrent p hp hpos i).2.1.differentiableAt_one).deriv
    obtain ⟨_,hW,hW₁,hWderiv⟩ := hw p hp hpos
    rw [hSumE,hSumF,← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ i, |angularSliceDeriv (stationWaveDensity W (Y i)) p +
          radialSliceDeriv (stationWaveFlux (Y i)) p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ((C+1) * stationWaveDensity W (Y i) p + (stationWaveResidual W (Y i) p)^2) :=
        Finset.sum_le_sum fun i _ =>
          stationWaveCurrent_bound hW (hy i p hp hpos) hC (zero_le_one.trans hW₁) hWderiv
      _ = (C+1) * E p + ∑ i, (stationWaveResidual W (Y i) p)^2 := by
        simp only [E,Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ (C+1) * E p + C * E p := add_le_add le_rfl (hr p hp hpos)
      _ = _ := by ring
  · intro r hs
    have hFace := stationWaveBall_face hs
    have hWpos : 0 ≤ W (R-r,r) := zero_le_one.trans (hw _ hFace hs.1).2.2.1
    have hTrace : E (R-r,r) + F (R-r,r) =
        ∑ i, ((deriv (fun x => Y i (R-x,x)) r)^2 + W (R-r,r)*(Y i (R-r,r))^2) := by
      dsimp only [E,F]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ =>
        stationWaveCurrent_trace W R r (hY₁ i _ hFace).differentiableAt_one)
    refine ⟨?_,hTrace⟩
    rw [hTrace]
    exact Finset.sum_nonneg fun i _ =>
      add_nonneg (sq_nonneg _) (mul_nonneg hWpos (sq_nonneg _))

end QG.Scalar.Measurements.Stations
