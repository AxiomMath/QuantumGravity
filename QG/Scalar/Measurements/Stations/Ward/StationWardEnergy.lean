import QG.Scalar.Measurements.Stations.Rays.StationCapOrders
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore

/-! Exact positive-cone energy of finitely many zero-rim traces. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff ENNReal Interval Topology

namespace QG.Scalar.Measurements.Stations

open private stationCap_hardy from QG.Scalar.Measurements.Stations.Rays.StationCapOrders

set_option autoImplicit false

theorem stationWardEnergy {d : ℝ} (hd : 0 < d) (F : Profile)
    (hF : ∀ j, (∀ s ∈ Icc 0 d, ContDiffAt ℝ 1 (F j) s) ∧ F j 0 = 0 ∧ F j d = 0)
    (s : Finset ModeIndex) :
    ∃ G : Profile, Function.support G ⊆ ↑s ∧
      (∀ j ∈ s, EqOn (G j) (F j) (Ioo 0 d)) ∧
      ∃ hG : energyDomain true d G,
        ‖faceEnergy hG‖^2 = ∑ j ∈ s, stationCapMode d (order true j) (F j) := by
  classical
  let G : Profile := fun j => if j ∈ s then (Ioo (0:ℝ) d).indicator (F j) else 0
  have hZero (j : ModeIndex) (hj : j ∉ s) : G j = 0 := ite_eq_right hj
  have hInterior (j : ModeIndex) (hj : j ∈ s) : EqOn (G j) (F j) (Ioo 0 d) := by
    intro x hx
    simp only [G, ite_eq_left hj, indicator_of_mem hx]
  have hClosed (j : ModeIndex) (hj : j ∈ s) : EqOn (G j) (F j) (Icc 0 d) := by
    intro x hx
    rcases lt_or_eq_of_le hx.1 with hLeft | rfl
    · rcases lt_or_eq_of_le hx.2 with hRight | rfl
      · exact hInterior j hj ⟨hLeft, hRight⟩
      · simp [G, hj, (hF j).2.2]
    · simp [G, hj, (hF j).2.1]
  have hRegular (j : ModeIndex) : ContDiffOn ℝ 1 (F j) (Icc 0 d) :=
    fun x hx => ((hF j).1 x hx).contDiffWithinAt
  have hMeasurable (j : ModeIndex) : Measurable (G j) ∧ ∀ x ∉ Ioo 0 d, G j x = 0 := by
    by_cases hj : j ∈ s
    · refine ⟨?_, fun x hx => by simp [G, hj, indicator_of_notMem hx]⟩
      rw [show G j = (Ioo (0:ℝ) d).indicator (F j) from ite_eq_left hj, ← piecewise_eq_indicator]
      exact ((hRegular j).continuousOn.mono Ioo_subset_Icc_self).measurable_piecewise
        continuousOn_const measurableSet_Ioo
    · rw [hZero j hj]
      exact ⟨measurable_const, fun _ _ => rfl⟩
  have hAC (j : ModeIndex) : AbsolutelyContinuousOnInterval (G j) 0 d := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hd.le]
    by_cases hj : j ∈ s
    · exact (hRegular j).congr (hClosed j hj)
    · rw [hZero j hj]
      exact contDiffOn_const
  let density (j : ModeIndex) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
    (deriv W x)^2 + (order true j : ℝ) * ((order true j : ℝ)+1) * (W x / x)^2
  let E (j : ModeIndex) : ℝ≥0∞ := ∫⁻ x in Ioo 0 d, ENNReal.ofReal (density j (G j) x)
  have hSum : energyForm true d G = ∑ j ∈ s, E j := by
    change (∑' j, E j) = _
    apply tsum_eq_sum
    intro j hj
    simp [E, density, hZero j hj, Pi.zero_def]
  have hNonneg (j : ModeIndex) (W : ℝ → ℝ) (x : ℝ) : 0 ≤ density j W x := by
    unfold density
    positivity
  have hModal (j : ModeIndex) (hj : j ∈ s) :
      E j = ENNReal.ofReal (stationCapMode d (order true j) (F j)) := by
    obtain ⟨hD, hQ, _⟩ := stationCap_hardy hd (hF j).1 (hF j).2.1
    have hInt : IntervalIntegrable (density j (F j)) volume 0 d := hD.add (hQ.const_mul _)
    calc
      E j = ∫⁻ x in Ioo 0 d, ENNReal.ofReal (density j (F j) x) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro x hx
        have he := (hInterior j hj).eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)
        simp only [density, he.deriv_eq, hInterior j hj hx]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).mp hInt)
          (Eventually.of_forall (hNonneg j (F j))), ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hd.le]
        rfl
  have hFinite (j : ModeIndex) (hj : j ∈ s) : E j < ⊤ :=
    (hModal j hj).trans_lt ENNReal.ofReal_lt_top
  have hEnergy : energyForm true d G < ⊤ := by
    rw [hSum]
    exact ENNReal.sum_lt_top.mpr hFinite
  have hG := faceEnergyDomain_of_finite hd hMeasurable hAC hEnergy
  refine ⟨G, fun j hj => by by_contra h; exact hj (hZero j h), hInterior, hG, ?_⟩
  rw [faceEnergy_norm_sq, hSum, ENNReal.toReal_sum (fun j hj => (hFinite j hj).ne)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hModal j hj, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg_of_forall hd.le (hNonneg j (F j))

end QG.Scalar.Measurements.Stations
