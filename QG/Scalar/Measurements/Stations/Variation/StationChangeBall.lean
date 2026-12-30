import QG.Scalar.Measurements.Stations.Variation.StationChangeShear
import QG.Scalar.Measurements.Stations.Variation.StationChangeMixed
import QG.Scalar.Measurements.Stations.Variation.StationChangeMetric

/-! The finite odd-mode norm on the radial ball. -/

noncomputable section

open MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open private stationChangeShear_dot_continuous
  from QG.Scalar.Measurements.Stations.Variation.StationChangeShear

set_option autoImplicit false

/-- The two Bessel bounds control the radial norm with one constant for all
finite sets of odd modes and all testing labels. -/
theorem stationChange_ball (c : Constants) {b : ℝ} (hb : 0 < b) :
    ∃ L > (0:ℝ), ∀ (w : Label) (H : Harmonics) (S : Finset ModeIndex),
      (∀ m ∈ S, m.type = .odd) →
      let h := stationChangeMetric c w
      let M := fun m => stationChangeMixed H m h
      let T := fun m => stationChangeShear H m h
      let A := fun m r => r^2 * (angular m * (M m r)^2 +
        2 * angular m * (angular m-2) * (T m r)^2)
      (∀ m ∈ S, Continuous (M m) ∧ Continuous (T m) ∧ IntegrableOn (A m) (Ioc 0 b)) ∧
      (∑ m ∈ S, ∫ r in Ioc 0 b, A m r) ≤ L * normAmp (amplitude c.hbar w)^2 := by
  obtain ⟨K, hK, hMetric⟩ := stationChange_metric c hb
  refine ⟨2 * K, mul_pos (by norm_num) hK, ?_⟩
  intro w H S hS h M T A
  obtain ⟨hc, hCost⟩ := hMetric w
  obtain ⟨hM, hMbound⟩ := stationChange_mixed H S hS h hc
  obtain ⟨hT, hTbound⟩ := stationChange_shear H S hS h hc
  have hA (m : ModeIndex) (hm : m ∈ S) : IntegrableOn (A m) (Ioc 0 b) := by
    have hCont : Continuous (A m) :=
      (continuous_id.pow 2).mul
        ((continuous_const.mul ((hM m hm).pow 2)).add (continuous_const.mul ((hT m hm).pow 2)))
    exact hCont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine ⟨fun m hm => ⟨hM m hm, hT m hm, hA m hm⟩, ?_⟩
  let R (r : ℝ) := r^2 * ∫ n : Angle, dot3 (h (r • n.val)) (h (r • n.val)) ∂solid
  have hR : Continuous R := by
    let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    have hSite : Continuous (fun p : ℝ × Angle => p.1 • p.2.val) :=
      continuous_fst.smul continuous_snd.subtype_val
    have hField : Continuous (fun p : ℝ × Angle => h (p.1 • p.2.val)) :=
      (continuous_pi fun i => continuous_pi fun j => hc i j).comp hSite
    have hIntegrand := stationChangeShear_dot_continuous hField hField
    have hIntegral : Continuous
        (fun r : ℝ => ∫ n : Angle, dot3 (h (r • n.val)) (h (r • n.val)) ∂solid) := by
      simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous (μ := solid)
        (f := fun (r : ℝ) (n : Angle) => dot3 (h (r • n.val)) (h (r • n.val)))
        hIntegrand isCompact_univ
    exact (continuous_id.pow 2).mul hIntegral
  have hPoint (r : ℝ) : (∑ m ∈ S, A m r) ≤ 2 * R r := by
    calc
      _ = r^2 * ((∑ m ∈ S, angular m * (M m r)^2) +
          ∑ m ∈ S, 2 * angular m * (angular m-2) * (T m r)^2) := by
        simp only [A, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ r^2 * ((∫ n : Angle, dot3 (h (r • n.val)) (h (r • n.val)) ∂solid) +
          ∫ n : Angle, dot3 (h (r • n.val)) (h (r • n.val)) ∂solid) :=
        mul_le_mul_of_nonneg_left (add_le_add (hMbound r) (hTbound r)) (sq_nonneg r)
      _ = _ := by unfold R; ring
  rw [← integral_finsetSum S hA]
  calc
    _ ≤ ∫ r in Ioc 0 b, 2 * R r :=
      setIntegral_mono_on (integrable_finsetSum S hA)
        ((continuous_const.mul hR).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc (fun r _ => hPoint r)
    _ = 2 * ∫ r in Ioo 0 b, R r := by rw [integral_Ioc_eq_integral_Ioo, integral_const_mul]
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hCost (by norm_num : 0 ≤ (2 : ℝ))

end QG.Scalar.Measurements.Stations
