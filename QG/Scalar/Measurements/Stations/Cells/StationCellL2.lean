import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QG.Scalar.Measurements.Stations.Cells.StationCellJoined

/-! The L² bound for a station cell and additivity for disjoint cells. -/

open Function MeasureTheory Set
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private stationCellIntegralDiagonal from QG.Scalar.Measurements.Stations.Cells.StationCellJoined

/-- The squared width of the supporting cell controls its squared L² norm by its derivative energy. -/
theorem stationCellL2 {l r B : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ B) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ Set.Ioo l r) :
    (∫ t in (0 : ℝ)..B, (u t) ^ 2) ≤ (r - l) ^ 2 * ∫ t in (0 : ℝ)..B, (deriv u t) ^ 2 := by
  let E := ∫ t in l..r, (deriv u t) ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall hlr.le fun _ => sq_nonneg _
  have hd : Continuous (deriv u) := hu.continuous_deriv (by simp)
  let μ := (volume : Measure ℝ).restrict (Ioc l r)
  let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hVol : μ.real univ = r - l := by
    rw [Measure.real, Measure.restrict_apply_univ]
    exact Real.volume_real_Ioc_of_le hlr.le
  have hLp : MemLp (deriv u) 2 μ :=
    (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).2 ((hd.pow 2).intervalIntegrable l r).1
  have hCS : (∫ t in l..r, |deriv u t|) ≤ Real.sqrt (r - l) * Real.sqrt E := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
      (f := fun _ => 1) (g := fun t => |deriv u t|)
      (.of_forall fun _ => zero_le_one) (.of_forall fun _ => abs_nonneg _)
      (memLp_const 1) (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hLp.norm)
    simpa only [intervalIntegral.integral_of_le hlr.le, E, one_mul, one_pow, sq_abs,
      Real.rpow_two, ← Real.sqrt_eq_rpow, integral_const, smul_eq_mul, mul_one, hVol] using h
  have hul : u l = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hs h).1)
  have hPoint (t : ℝ) (ht : t ∈ Icc l r) : (u t) ^ 2 ≤ (r - l) * E := by
    have hFTC : (∫ x in l..t, deriv u x) = u t := by
      simpa only [hul, sub_zero] using intervalIntegral.integral_deriv_eq_sub
        (fun x _ => hu.differentiable (by simp) x) (hd.intervalIntegrable l t)
    have hAbs : |u t| ≤ Real.sqrt (r - l) * Real.sqrt E := calc
      |u t| = |∫ x in l..t, deriv u x| := by rw [hFTC]
      _ ≤ ∫ x in l..t, |deriv u x| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ x in l..r, |deriv u x| := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (.of_forall fun _ => abs_nonneg _) (hd.abs.intervalIntegrable l r)
      _ ≤ _ := hCS
    simpa only [sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hlr.le), Real.sq_sqrt hE] using
      pow_le_pow_left₀ (abs_nonneg (u t)) hAbs 2
  have hSupport : support (fun t => (u t) ^ 2) ⊆ Ioc l r := by
    intro t ht
    have htu : t ∈ support u := fun hz => ht (by simp [hz])
    exact Ioo_subset_Ioc_self (hs (subset_tsupport u htu))
  have hLocal : (∫ t in (0 : ℝ)..B, (u t) ^ 2) = ∫ t in l..r, (u t) ^ 2 :=
    (intervalIntegral.integral_eq_integral_of_support_subset
      (hSupport.trans (Ioc_subset_Ioc hl hr))).trans
      (intervalIntegral.integral_eq_integral_of_support_subset hSupport).symm
  calc
    (∫ t in (0 : ℝ)..B, (u t) ^ 2) = ∫ t in l..r, (u t) ^ 2 := hLocal
    _ ≤ ∫ _ in l..r, (r - l) * E := intervalIntegral.integral_mono_on hlr.le
      ((hu.continuous.pow 2).intervalIntegrable l r) (continuous_const.intervalIntegrable l r) hPoint
    _ = (r - l) ^ 2 * E := by
      rw [intervalIntegral.integral_const, smul_eq_mul, pow_two, mul_assoc]
    _ ≤ (r - l) ^ 2 * ∫ t in (0 : ℝ)..B, (deriv u t) ^ 2 := mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval hl hlr.le hr
        (.of_forall fun _ => sq_nonneg _) ((hd.pow 2).intervalIntegrable 0 B)) (sq_nonneg _)

/-- Separated cells have no cross terms in the squared integral for any oriented endpoint. -/
theorem stationCellJoined_L2 {ι : Type} [Fintype ι] {u : ι → ℝ → ℝ} (B : ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (h : ∀ i j, i ≠ j → Disjoint (tsupport (u i)) (tsupport (u j))) :
    (∫ t in (0 : ℝ)..B, (∑ i, u i t) ^ 2) = ∑ i, ∫ t in (0 : ℝ)..B, (u i t) ^ 2 := by
  simp only [pow_two, Finset.sum_mul_sum]
  refine stationCellIntegralDiagonal B (fun i j t => u i t * u j t)
    (fun i j => (hu i).continuous.mul (hu j).continuous) fun i j hij => ?_
  have hZero (t : ℝ) : u i t * u j t = 0 := by
    by_cases hi : t ∈ tsupport (u i)
    · have hj : t ∉ tsupport (u j) := fun hj => Set.disjoint_left.mp (h i j hij) hi hj
      rw [image_eq_zero_of_notMem_tsupport hj, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hi, zero_mul]
  simp only [hZero, intervalIntegral.integral_zero]

end QG.Scalar.Measurements.Stations
