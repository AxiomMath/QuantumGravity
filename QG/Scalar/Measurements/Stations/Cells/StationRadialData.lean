import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
import QG.Scalar.Measurements.Stations.Cells.StationCellPhysicalSource

/-! Time data for the advanced wave equation. -/

open Set Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveTime_support (g : ℝ × ℝ → ℝ) (i : ℕ) :
    tsupport (stationWaveTime g i) ⊆ tsupport g := by
  refine closure_minimal (fun p hp => ?_) (isClosed_tsupport g)
  by_contra h
  have hz : g =ᶠ[𝓝 p] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp h
  have hc : Tendsto (fun t : ℝ => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact hp (((hz.comp_tendsto hc).iteratedDeriv_eq i).trans iteratedDeriv_fun_const_zero)

/-- The compact source and the smooth cutoff of the regular part of the
potential both enter the fixed-degree equation with these time derivatives. -/
structure StationRadialData (d : ℕ) (f : ℝ × ℝ → ℝ) : Prop where
  compact : HasCompactSupport f
  continuous : ∀ i ≤ d, Continuous (stationWaveTime f i)
  time : ∀ x : ℝ, ContDiff ℝ (↑d : WithTop ℕ∞) (fun t => f (t,x))

variable {d : ℕ} {f : ℝ × ℝ → ℝ}

theorem StationRadialData.jets (h : StationRadialData d f) (i : ℕ) (hi : i ≤ d) :
    Continuous (stationWaveTime f i) ∧ HasCompactSupport (stationWaveTime f i) :=
  ⟨h.continuous i hi,h.compact.of_isClosed_subset (isClosed_tsupport _)
    (stationWaveTime_support f i)⟩

theorem StationRadialData.derivative (h : StationRadialData d f) (i : ℕ) (hi : i < d) (t x : ℝ) :
    HasDerivAt (fun s => stationWaveTime f i (s,x)) (stationWaveTime f (i+1) (t,x)) t := by
  simp only [stationWaveTime,iteratedDeriv_succ]
  exact ((h.time x).differentiable_iteratedDeriv i (by exact_mod_cast hi) t).hasDerivAt

theorem stationRadialData_smooth (hf : ContDiff ℝ (↑d : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    StationRadialData d f := by
  refine ⟨hc,?_,fun x => hf.comp (contDiff_id.prodMk contDiff_const)⟩
  intro i hi
  exact continuous_iff_continuousAt.mpr fun p =>
    (stationWaveTime_regular i 0 (hf.contDiffAt.of_le (by exact_mod_cast
      (show 0+i ≤ d by omega)))).continuousAt

theorem stationRadialData_source (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {b : ℝ} (hz : ∀ j ≤ d, ∀ x, iteratedDeriv j (fun t => f (t,x)) b = 0) :
    StationRadialData d (stationCellPhysicalSource b f) := by
  have h (i) (hi : i ≤ d) :=
    stationCellPhysicalSource_jet hf hc (d := d+1) (b := b)
      (fun j hj => hz j (Nat.le_of_lt_succ hj)) i (Nat.lt_succ_of_le hi)
  have hComp := (h 0 (Nat.zero_le _)).2.2.2.1
  simp only [iteratedDeriv_zero,Prod.eta] at hComp
  refine ⟨hComp,fun i hi => (h i hi).2.1,?_⟩
  intro x
  rw [contDiff_nat_iff_iteratedDeriv]
  exact ⟨fun i hi => (h i hi).2.1.comp (continuous_id.prodMk continuous_const),
    fun i hi t => ((h i hi.le).2.2.2.2.2 (Nat.succ_lt_succ hi) x t).differentiableAt⟩

end QG.Scalar.Measurements.Stations
