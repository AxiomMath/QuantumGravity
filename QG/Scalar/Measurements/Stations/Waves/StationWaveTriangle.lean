import QG.Scalar.Measurements.Stations.Waves.StationWaveComparison
import QG.Scalar.Measurements.Stations.Waves.StationWaveJoined

/-! Triangular energy comparison for the differentiated fields. -/

noncomputable section

open Set Filter MeasureTheory QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- Integrate the sum of the currents with two angular powers per
missing time derivative. Only the final spacelike energy is retained. -/
theorem stationWaveWeight_triangle {D B R : ℝ} (hD : 1 ≤ D) (hB : 0 ≤ B)
    (hR : 0 < R) (j : ℕ) (E F : ℕ → ℝ × ℝ → ℝ)
    (hExt : ∀ i ≤ j, ∃ E₀ F₀ : ℝ × ℝ → ℝ,
      ContinuousOn E₀ (seedMasterGraphTriangle 1 R) ∧
      ContinuousOn F₀ (seedMasterGraphTriangle 1 R) ∧
      (∀ u ∈ Icc 0 R, F₀ (u,0) = 0) ∧
      ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → E₀ p = E i p ∧ F₀ p = F i p)
    (hReg : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → ∀ i ≤ j,
      ContDiffAt ℝ 1 (E i) p ∧ ContDiffAt ℝ 1 (F i) p)
    (hE : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → ∀ i ≤ j, 0 ≤ E i p)
    (hDiv : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → ∀ i ≤ j,
      |angularSliceDeriv (E i) p + radialSliceDeriv (F i) p| ≤
        B * (E i p + D^2 * ∑ a ∈ Finset.range i, E a p))
    (hGraph : ∀ r ∈ Ioc 0 R, ∀ i ≤ j, 0 ≤ E i (R-r,r) + F i (R-r,r))
    (hi : ∀ i ≤ j, IntervalIntegrable (fun r => E i (R-r,r) + F i (R-r,r)) volume 0 R) :
    (∫ r in (0:ℝ)..R, E j (0,r)) ≤ Real.exp (B*((j:ℝ)+1)*R) *
      stationWaveWeight D j (fun i => ∫ r in (0:ℝ)..R, E i (R-r,r) + F i (R-r,r)) := by
  choose! E₀ F₀ hE₀ hF₀ hAxis hMatch using hExt
  let weight (A : ℕ → ℝ × ℝ → ℝ) (p : ℝ × ℝ) := stationWaveWeight D j (fun i => A i p)
  have hFin {i} (hi : i ∈ Finset.range (j+1)) := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hCont (A : ℕ → ℝ × ℝ → ℝ)
      (ha : ∀ i ≤ j, ContinuousOn (A i) (seedMasterGraphTriangle 1 R)) :
      ContinuousOn (weight A) (seedMasterGraphTriangle 1 R) :=
    continuousOn_finsetSum _ fun _ hi => continuousOn_const.mul (ha _ (hFin hi))
  have hWF (t) (ht : t ∈ Icc 0 R) : weight F₀ (t,0) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp only [hAxis i (hFin hi) t ht,mul_zero]
  have hEq (p) (hp : p ∈ seedMasterGraphTriangle 1 R) (hr : 0 < p.2) :
      weight E₀ p = weight E p ∧ weight F₀ p = weight F p := by
    refine ⟨Finset.sum_congr rfl fun i hi => ?_,Finset.sum_congr rfl fun i hi => ?_⟩
    · simp only [(hMatch i (hFin hi) p hp hr).1]
    · simp only [(hMatch i (hFin hi) p hp hr).2]
  have hJoin (p) (hp : p ∈ seedMasterGraphTriangle 1 R) (hr : 0 < p.2) :=
    stationWaveJoined hD hB j E F p (hReg p hp hr) (hE p hp hr) (hDiv p hp hr)
  have hSum (r : ℝ) : weight E (R-r,r) + weight F (R-r,r) =
      stationWaveWeight D j (fun i => E i (R-r,r) + F i (R-r,r)) := by
    simp only [weight,stationWaveWeight,mul_add,Finset.sum_add_distrib]
  have hWG (r) (hr : r ∈ Ioc 0 R) : 0 ≤ weight E (R-r,r) + weight F (R-r,r) := by
    rw [hSum]
    exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (pow_nonneg (zero_le_one.trans hD) _) (hGraph r hr i (hFin hi))
  have hComp := stationWaveComparison hR (show 0 ≤ B*((j:ℝ)+1) by positivity)
    (weight E) (weight F) (weight E₀) (weight F₀) (hCont _ hE₀) (hCont _ hF₀) hWF hEq
    (fun p hp hr => ⟨(hJoin p hp hr).1,(hJoin p hp hr).2.1⟩) hWG
    (fun p hp hr => (abs_le.mp (hJoin p hp hr).2.2).1)
  simp_rw [hSum] at hComp
  rw [stationWaveWeight_integral (D := D) j (fun i r => E i (R-r,r) + F i (R-r,r)) hi] at hComp
  have hCut (r : ℝ) (hr : r ∈ Icc 0 R) : ((0:ℝ),r) ∈ seedMasterGraphTriangle 1 R :=
    ⟨hr,le_rfl,mul_nonneg zero_le_one (sub_nonneg.mpr hr.2)⟩
  have hInt (A A₀ : ℝ × ℝ → ℝ) (hA : ContinuousOn A₀ (seedMasterGraphTriangle 1 R))
      (he : ∀ r ∈ Ioc 0 R, A₀ (0,r) = A (0,r)) :
      IntervalIntegrable (fun r => A (0,r)) volume 0 R := by
    have hc : ContinuousOn (fun r => A₀ (0,r)) (Icc 0 R) :=
      hA.comp (continuous_const.prodMk continuous_id).continuousOn hCut
    refine (hc.intervalIntegrable_of_Icc hR.le).congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_uIoc : MeasurableSet (uIoc (0:ℝ) R))] with r hr
    exact he r (by simpa only [uIoc_of_le hR.le] using hr)
  refine le_trans ?_ hComp
  apply intervalIntegral.integral_mono_on_of_le_Ioo hR.le
    (hInt _ _ (hE₀ j le_rfl) (fun r hr => (hMatch j le_rfl _ (hCut r ⟨hr.1.le,hr.2⟩) hr.1).1))
    (hInt _ _ (hCont _ hE₀) (fun r hr => (hEq _ (hCut r ⟨hr.1.le,hr.2⟩) hr.1).1))
  intro r hr
  exact stationWaveWeight_last hD j _ (hE _ (hCut r (Ioo_subset_Icc_self hr)) hr.1)

end QG.Scalar.Measurements.Stations
