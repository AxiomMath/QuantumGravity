import QG.Scalar.Measurements.Stations.Variation.StationChangeCost
import QG.Scalar.Measurements.Stations.Variation.StationChangeSubtract
import QG.Scalar.Measurements.Stations.Variation.StationVarySlots

/-! The change in the velocity pairing for the same finite odd Cauchy list. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel.Null (ModeIndex angular)
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

theorem stationChange_bound {b R E L Z : ℝ} (hb : 0 < b) (hR : 0 ≤ R) (hZ : 0 < Z)
    (S : Finset ModeIndex) (hS : ∀ m ∈ S, m.type = .odd)
    (M T f g : ModeIndex → ℝ → ℝ)
    (J : ModeIndex → ℝ × ℝ → ℝ) (hJ : StationVarySlice b J)
    (hL : StationVaryForm b J 0 0 L)
    (A B : ℝ → ℝ)
    (hA : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 A r ∧ 0 < A r)
    (hB : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 B r ∧ 0 < B r)
    (hD : ∀ r ∈ Icc 0 b, |(A r)⁻¹ - (B r)⁻¹| ≤ R ∧
      b * |deriv A r / (A r)^2 - deriv B r / (B r)^2| ≤ R) :
    let G := fun m r => r^2 * (angular m * (M m r)^2 +
      2 * angular m * (angular m-2) * (T m r)^2)
    let C := fun m => (Real.sqrt (angular m/(angular m-2)) * (angular m-2)) / Z
    (∀ m ∈ S, Continuous (M m) ∧ Continuous (T m) ∧ IntegrableOn (G m) (Ioc 0 b)) →
    (∑ m ∈ S, ∫ r in Ioc 0 b, G m r) ≤ E →
    (∀ m ∈ S, ContinuousOn (f m) (Icc 0 b) ∧ ContinuousOn (g m) (Icc 0 b)) →
    (∀ m ∈ S, ∀ r ∈ Ioo 0 b, DifferentiableAt ℝ (fun s => T m s / (A s)^2) r ∧
      f m r = -C m * (M m r / A r - r * A r * deriv (fun s => T m s / (A s)^2) r)) →
    (∀ m ∈ S, ∀ r ∈ Ioo 0 b, DifferentiableAt ℝ (fun s => T m s / (B s)^2) r ∧
      g m r = -C m * (M m r / B r - r * B r * deriv (fun s => T m s / (B s)^2) r)) →
    |∑ m ∈ S, ∫ r in (0:ℝ)..b, (f m r - g m r) * J m (0,r)| ≤
      4 * R * Real.sqrt E * Real.sqrt (2*L) / Z := by
  intro G C hG hE hfg hf hg
  let q (m : ModeIndex) (r : ℝ) := J m (0,r)
  let p (m : ModeIndex) (r : ℝ) := stationWaveTime (J m) 1 (0,r)
  let u (r : ℝ) := (A r)⁻¹ - (B r)⁻¹
  let v (r : ℝ) := deriv A r / (A r)^2 - deriv B r / (B r)^2
  let F (m : ModeIndex) (r : ℝ) :=
    M m r * (u r * q m r) + T m r * (u r * (q m r + r * deriv (q m) r) + v r * (r * q m r))
  let K (m : ModeIndex) := Real.sqrt (angular m / (angular m - 2)) * (angular m - 2)
  have hReg (m : ModeIndex) (r : ℝ) (hr : r ∈ Icc 0 b) :
      ContDiffAt ℝ 1 (stationWaveTime (J m) 0) (0,r) :=
    (hJ m 0 (by decide)).1 r hr
  have hq (m : ModeIndex) (r : ℝ) (hr : r ∈ Icc 0 b) : ContDiffAt ℝ 1 (q m) r := by
    have hLine : ContDiffAt ℝ 1 (fun s : ℝ => ((0:ℝ),s)) r :=
      contDiffAt_const.prodMk contDiffAt_id
    simpa only [q, stationWaveTime_zero, Function.comp_def] using (hReg m r hr).comp r hLine
  have hEnd (m : ModeIndex) : q m b = 0 := by
    simpa only [q, stationWaveTime_zero] using (hJ m 0 (by decide)).2.2
  have hSub (m : ModeIndex) (hm : m ∈ S) :
      IntegrableOn (F m) (Ioc 0 b) ∧
        (∫ r in (0:ℝ)..b, (f m r - g m r) * q m r) =
          -C m * ∫ r in (0:ℝ)..b, F m r :=
    stationChange_subtract hb (c := C m) hA hB (hq m) (hG m hm).2.1 (hG m hm).1
      (hfg m hm).1 (hfg m hm).2 (hEnd m) (hf m hm) (hg m hm)
  have hSlots := StationVaryForm.slots hb hL hReg S hS
  simp only [stationWaveTime_zero, pow_zero, div_one] at hSlots
  have hCost : |∑ m ∈ S, K m * ∫ r in (0:ℝ)..b, F m r| ≤
      4 * R * Real.sqrt E * Real.sqrt (2*L) :=
    stationChange_cost hb hR S hS M T q p u v (fun r hr => hD r (Ioo_subset_Icc_self hr))
      (fun m hm => (hSub m hm).1) (fun m hm => (hG m hm).2.2) hSlots.1 hE hSlots.2
  have hSum : (∑ m ∈ S, ∫ r in (0:ℝ)..b, (f m r - g m r) * q m r) =
      -((∑ m ∈ S, K m * ∫ r in (0:ℝ)..b, F m r) / Z) := by
    calc
      _ = ∑ m ∈ S, -((K m * ∫ r in (0:ℝ)..b, F m r) / Z) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [(hSub m hm).2]
        unfold C K
        ring
      _ = _ := by rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  change |∑ m ∈ S, ∫ r in (0:ℝ)..b, (f m r - g m r) * q m r| ≤ _
  rw [hSum, abs_neg, abs_div, abs_of_pos hZ]
  exact div_le_div_of_nonneg_right hCost hZ.le

end QG.Scalar.Measurements.Stations
