import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingEnergyFilter
import QG.Spectral.Powers

/-! The centre can be moved to the nearest endpoint of the supported
energy interval while keeping the same filtered range. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral MeasureTheory Set

namespace QG.Scalar.Binding.PressureFillingCentreClamp

open QG.Canonical.BodyPlacement (Supported)
open PressureFillingEnergyFilter (bodyEnergy energyDeviation)
open private energyDeviation_measurable energy_label_ae from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingEnergyFilter

/-- Metric projection onto the supported energy interval. -/
def clipCentre (lo hi e : ℝ) : ℝ := max lo (min hi e)

theorem clipCentre_mem {lo hi : ℝ} (h : lo ≤ hi) (e : ℝ) : clipCentre lo hi e ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem abs_sub_clipCentre_le {lo hi y : ℝ} (hy : y ∈ Icc lo hi) (e : ℝ) :
    |y - clipCentre lo hi e| ≤ |y - e| := by
  by_cases hlow : e < lo
  · have hyE := hlow.le.trans hy.1
    rw [clipCentre, min_eq_right (hyE.trans hy.2), max_eq_left hlow.le,
      abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr hyE)]
    exact sub_le_sub_left hlow.le _
  by_cases hhigh : hi < e
  · have hyE := hy.2.trans hhigh.le
    rw [clipCentre, min_eq_left hhigh.le, max_eq_right (hy.1.trans hy.2),
      abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr hyE)]
    exact neg_le_neg (sub_le_sub_left hhigh.le _)
  rw [clipCentre, min_eq_right (le_of_not_gt hhigh), max_eq_right (le_of_not_gt hlow)]

/-- Recentring after spectral selection keeps the original graph domain
and weakly decreases the actual scaled energy RMS on every vector. -/
theorem energy_graph_clipCentre {c : Constants} (x : Realized c) {v w : x.H.E}
    {A lo hi e : ℝ} (hv : Supported x v (fun _ k _ => BH.Body.energy c k ∈ Icc lo hi))
    (hw : Graph (x.F.charge.mult (energyDeviation c A e)) v w) :
    ∃ w', Graph (x.F.charge.mult (energyDeviation c A (clipCentre lo hi e))) v w' ∧ ‖w'‖ ≤ ‖w‖ := by
  have h := graphOfDomination (S := x.F.charge) (energyDeviation_measurable c A (clipCentre lo hi e))
    (energyDeviation_measurable c A e) hw (C := 1) zero_le_one ?_
  · simpa only [one_mul] using h
  · filter_upwards [energy_label_ae x hv] with q hq
    simp only [energyDeviation, Complex.norm_real, Real.norm_eq_abs, abs_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub_clipCentre_le hq e) (abs_nonneg _)

end QG.Scalar.Binding.PressureFillingCentreClamp
