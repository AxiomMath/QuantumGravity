import QG.Scalar.Measurements.Stations.Cells.StationCellMode
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore

/-! Sum the positive-face estimates over the full infinite harmonic series. -/

open Set MeasureTheory QG.ScalarModel.Null
open scoped ContDiff ENNReal

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem station_ofReal_sum {f : ModeIndex → ℝ} {x : ℝ} (hn : ∀ m, 0 ≤ f m)
    (h : HasSum f x) : (∑' m, ENNReal.ofReal (f m)) = ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hn h.summable,h.tsum_eq]

/-- The half-order estimate costs only the unweighted coefficient mass.
The angular part of the energy costs one additional angular moment. -/
theorem stationCellSeries {I : Band} {B w l L Q Z : ℝ} (hb : 0 < B) (hw : 0 < w)
    (hI : I.B ≤ B) (hl : 0 < l) (hL : 0 < L)
    {q : ModeIndex → ℝ} (hq : ∀ m, 0 ≤ q m) (hQ : HasSum q Q)
    (hZ : HasSum (fun m => angular m * q m) Z)
    {F : Profile} (hF : ∀ m,
      ContDiff ℝ ∞ (F m) ∧ tsupport (F m) ⊆ I.range ∧
      (∫ t in (0:ℝ)..B, (F m t)^2) ≤ w^2 * ∫ t in (0:ℝ)..B, (deriv (F m) t)^2)
    (hd : ∀ m, l/w*q m ≤ (∫ t in (0:ℝ)..B, (deriv (F m) t)^2) ∧
      (∫ t in (0:ℝ)..B, (deriv (F m) t)^2) ≤ L/w*q m)
    (hOdd : ∀ m, m.type ≠ .odd → F m = 0) :
    energyDomain true B F ∧ halfNorm F ^ 2 ≤ 2*L*Q ∧
      l/w*Q ≤ (energyForm true B F).toReal ∧
      (energyForm true B F).toReal ≤ L/w*Q + L*w/I.A^2 * Z := by
  have ha (m : ModeIndex) : 0 ≤ angular m := by unfold angular; positivity
  have hQ₀ : 0 ≤ Q := HasSum.nonneg hq hQ
  have hZ₀ : 0 ≤ Z := HasSum.nonneg (fun m => mul_nonneg (ha m) (hq m)) hZ
  have hMode (m : ModeIndex) := stationCellMode hb hw hI (hF m).1 (hF m).2.1 (hF m).2.2
    (hd m).1 (hd m).2 m (hOdd m)
  have hLo : ENNReal.ofReal (l/w*Q) ≤ energyForm true B F := by
    rw [← station_ofReal_sum (fun m => mul_nonneg (by positivity) (hq m)) (hQ.mul_left (l/w))]
    exact ENNReal.tsum_le_tsum fun m => (hMode m).1
  have hHi : energyForm true B F ≤ ENNReal.ofReal (L/w*Q + L*w/I.A^2 * Z) := by
    have h := (hQ.mul_left (L/w)).add (hZ.mul_left (L*w/I.A^2))
    rw [← station_ofReal_sum (fun m => add_nonneg (mul_nonneg (by positivity) (hq m))
      (mul_nonneg (by positivity) (mul_nonneg (ha m) (hq m)))) h]
    exact ENNReal.tsum_le_tsum fun m => (hMode m).2.1
  have hHalf : halfSq F ≤ ENNReal.ofReal (2*L*Q) := by
    rw [halfSq,← ENNReal.tsum_mul_left,← station_ofReal_sum
      (fun m => mul_nonneg (by positivity) (hq m)) (hQ.mul_left (2*L))]
    exact ENNReal.tsum_le_tsum fun m => (hMode m).2.2
  have hFin := hHi.trans_lt ENNReal.ofReal_lt_top
  have hInside : I.range ⊆ Ioo 0 B := Ioo_subset_Ioo (sub_pos.mpr I.inside.2).le hI
  refine ⟨faceEnergyDomain_of_finite hb ?_ ?_ hFin,?_,?_,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hHi⟩
  · exact fun m => ⟨(hF m).1.continuous.measurable,fun _ ht =>
      image_eq_zero_of_notMem_tsupport fun h => ht (hInside ((hF m).2.1 h))⟩
  · exact fun m => ((contDiff_infty.mp (hF m).1) 1).contDiffOn.absolutelyContinuousOnInterval
  · rw [halfNorm, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hHalf
  · simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ l/w*Q)] using
      ENNReal.toReal_mono hFin.ne hLo

end QG.Scalar.Measurements.Stations
