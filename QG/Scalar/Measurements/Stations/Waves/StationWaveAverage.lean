import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeColumn
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Time averaging in a fixed compact subinterval of the period. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The time marginal before taking the radial L² representative. -/
def stationWaveAverage (l : ℝ) (k : ℤ) (Y : ℝ × ℝ → ℂ) (ψ : ℝ → ℝ) (r : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..l, Y (t,r) * (ψ t : ℂ) * (fourier k (t : AddCircle l) : ℂ)

/-- The derivatives of a time test have a geometric majorant. K is a
fixed compact set inside the open period. -/
structure StationWaveTimeTest (l : ℝ) (K : Set ℝ) (A L : ℝ) (n : ℕ) (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  support : tsupport ψ ⊆ K
  bound : ∀ t ∈ Icc (0:ℝ) l, ∀ i ≤ n, |iteratedDeriv i ψ t| ≤ L*A^i

variable {l A L : ℝ} {K : Set ℝ} {n j : ℕ} {ψ : ℝ → ℝ}

theorem StationWaveTimeTest.lower (h : StationWaveTimeTest l K A L n ψ) (hj : j ≤ n) :
    StationWaveTimeTest l K A L j ψ :=
  ⟨h.smooth,h.support,fun t ht i hi => h.bound t ht i (hi.trans hj)⟩

theorem StationWaveTimeTest.deriv (h : StationWaveTimeTest l K A L (n+1) ψ) :
    StationWaveTimeTest l K A (L*A) n (deriv ψ) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.smooth).2, tsupport_deriv_subset.trans h.support, ?_⟩
  intro t ht i hi
  have h' := h.bound t ht (i+1) (Nat.succ_le_succ hi)
  rwa [iteratedDeriv_succ', pow_succ', ← mul_assoc] at h'

theorem StationWaveTimeTest.normalize (h : StationWaveTimeTest l K A L n ψ)
    (hL : 0 < L) :
    StationWaveTimeTest l K A 1 n (fun t => L⁻¹ * ψ t) := by
  refine ⟨contDiff_const.mul h.smooth,tsupport_mul_subset_right.trans h.support,?_⟩
  intro t ht i hi
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hL), one_mul]
  exact (inv_mul_le_iff₀ hL).mpr (h.bound t ht i hi)

theorem stationWaveAverage_const_mul {k : ℤ} {Y : ℝ × ℝ → ℂ} {r : ℝ} :
    stationWaveAverage l k Y (fun t => L * ψ t) r = L • stationWaveAverage l k Y ψ r := by
  rw [stationWaveAverage, stationWaveAverage, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Complex.ofReal_mul,Complex.real_smul]
  ring

theorem StationWaveTimeTest.price (h : StationWaveTimeTest l K A L n ψ)
    (hL : 0 < L) {k : ℤ} {Y : ℝ × ℝ → ℂ} {r M : ℝ}
    (bound : ∀ φ : ℝ → ℝ, StationWaveTimeTest l K A 1 n φ →
      ‖stationWaveAverage l k Y φ r‖ ≤ M) :
    ‖stationWaveAverage l k Y ψ r‖ ≤ L*M := by
  have hB := bound _ (h.normalize hL)
  rwa [stationWaveAverage_const_mul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hL).le,inv_mul_le_iff₀ hL] at hB

theorem stationWaveTimeTest_exists {l A : ℝ} (hA : 1 ≤ A) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (n : ℕ) :
    ∃ L > (0:ℝ), StationWaveTimeTest l (tsupport ψ) A L n ψ := by
  let g (t : ℝ) := ∑ i ∈ Finset.range (n+1), |iteratedDeriv i ψ t|
  have hc : Continuous g := continuous_finsetSum _ fun i _ =>
    (hψ.continuous_iteratedDeriv i (by simp)).abs
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := l)).bddAbove_image hc.continuousOn
  refine ⟨max M 1,zero_lt_one.trans_le (le_max_right ..),hψ,Subset.rfl,?_⟩
  intro t ht i hi
  have hs : |iteratedDeriv i ψ t| ≤ g t :=
    Finset.single_le_sum (f := fun j => |iteratedDeriv j ψ t|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (hs.trans ((hM (mem_image_of_mem g ht)).trans (le_max_left ..))).trans
    (le_mul_of_one_le_right (zero_le_one.trans (le_max_right ..)) (one_le_pow₀ hA))

end QG.Scalar.Measurements.Stations
