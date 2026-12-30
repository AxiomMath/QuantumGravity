import QG.Scalar.Fields.Flight.Columns.FlightFrameHomogeneous

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

def flightFrameCutMultiplier (a : Space3 → ℂ) (l : ℝ) (k : Space3) : ℂ :=
  {z : Space3 | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ l^4}.indicator (fun z => a ((l^2)⁻¹ • z)) k

theorem flight_frame_cut_power {a : Space3 → ℂ} {d : ℝ}
    (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (h : FlightFrameHomogeneous d a)
    (hd : |d| ≤ 1) :
    ∃ C ≥ (0:ℝ), ∀ l : ℝ, 2 ≤ l → Measurable (flightFrameCutMultiplier a l) ∧
      (∀ k, ‖flightFrameCutMultiplier a l k‖ ≤ C*l^2) ∧
      ∀ k, ‖(l^2)⁻¹ • k‖ ∈ Icc (1/4:ℝ) 4 →
        flightFrameCutMultiplier a l k = a ((l^2)⁻¹ • k) := by
  have hsphere : Metric.sphere (0 : Space3) 1 ⊆ ({0}ᶜ : Set Space3) := by
    intro x hx
    change x ≠ 0
    intro he
    have hnorm := mem_sphere_zero_iff_norm.mp hx
    simp [he] at hnorm
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : Space3) 1).exists_bound_of_continuousOn
    (ha.continuousOn.mono hsphere)
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hRadial (x : Space3) (hx : x ≠ 0) : ‖a x‖ ≤ ‖x‖ ^ d * C := by
    have hxPos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : Space3 := ‖x‖⁻¹ • x
    have hu : u ≠ 0 := smul_ne_zero (inv_ne_zero hxPos.ne') hx
    have huSphere : u ∈ Metric.sphere (0 : Space3) 1 := by
      rw [mem_sphere_zero_iff_norm]
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxPos.le), inv_mul_cancel₀ hxPos.ne']
    have hRestore : ‖x‖ • u = x := smul_inv_smul₀ hxPos.ne' x
    have he := h ‖x‖ hxPos u hu
    rw [hRestore] at he
    rw [he, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hxPos.le _)]
    exact mul_le_mul_of_nonneg_left ((hB u huSphere).trans (le_max_left _ _))
      (Real.rpow_nonneg hxPos.le _)
  have haMeas : Measurable a := ha.continuousOn.measurable_of_countable_compl
    (by simpa only [compl_compl] using Set.countable_singleton (0 : Space3))
  refine ⟨C, hC, fun l hl => ?_⟩
  have hl2 : 4 ≤ l ^ 2 := by nlinarith [sq_nonneg (l - 2)]
  have hpos : 0 < l ^ 2 := by linarith
  have hNormScale (k : Space3) : ‖(l ^ 2)⁻¹ • k‖ = ‖k‖ / l ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), div_eq_mul_inv, mul_comm]
  let S := {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l ^ 4}
  have hSMeas : MeasurableSet S := by
    change MeasurableSet ((fun k : Space3 => ‖k‖) ⁻¹' Icc (1 : ℝ) (l ^ 4))
    exact continuous_norm.measurable isClosed_Icc.measurableSet
  have hScaleMeas : Measurable (fun k : Space3 => (l ^ 2)⁻¹ • k) :=
    ((continuous_id : Continuous (fun k : Space3 => k)).const_smul (l ^ 2)⁻¹).measurable
  refine ⟨(haMeas.comp hScaleMeas).indicator hSMeas, ?_, ?_⟩
  · intro k
    by_cases hk : k ∈ S
    · rw [flightFrameCutMultiplier, indicator_of_mem hk]
      let q : Space3 := (l ^ 2)⁻¹ • k
      have hAnn : 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l ^ 4 := hk
      have hNormQ : ‖q‖ = ‖k‖ / l ^ 2 := hNormScale k
      have hLower : (l ^ 2)⁻¹ ≤ ‖q‖ := by
        rw [hNormQ, ← one_div]
        exact div_le_div_of_nonneg_right hAnn.1 hpos.le
      have hUpper : ‖q‖ ≤ l ^ 2 := by
        rw [hNormQ, div_le_iff₀ hpos, ← pow_add]
        exact hAnn.2
      have hqPos : 0 < ‖q‖ := (inv_pos.mpr hpos).trans_le hLower
      have hPower : ‖q‖ ^ d ≤ l ^ 2 := by
        rcases le_or_gt 1 ‖q‖ with hge | hlt
        · calc
            _ ≤ ‖q‖ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge (abs_le.mp hd).2
            _ ≤ _ := by rwa [Real.rpow_one]
        · calc
            _ ≤ ‖q‖ ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hqPos hlt.le (abs_le.mp hd).1
            _ ≤ _ := by rwa [Real.rpow_neg_one, inv_le_comm₀ hqPos hpos]
      calc
        ‖a q‖ ≤ ‖q‖ ^ d * C := hRadial q (norm_pos_iff.mp hqPos)
        _ ≤ l ^ 2 * C := mul_le_mul_of_nonneg_right hPower hC
        _ = _ := mul_comm _ _
    · rw [flightFrameCutMultiplier, indicator_of_notMem hk, norm_zero]
      exact mul_nonneg hC hpos.le
  · intro k hk
    unfold flightFrameCutMultiplier
    apply indicator_of_mem
    rw [hNormScale] at hk
    have hLower := (le_div_iff₀ hpos).mp hk.1
    have hUpper := (div_le_iff₀ hpos).mp hk.2
    change 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l ^ 4
    refine ⟨by linarith, hUpper.trans ?_⟩
    calc
      _ ≤ l ^ 2 * l ^ 2 := mul_le_mul_of_nonneg_right hl2 hpos.le
      _ = _ := by ring

end QG.Scalar.Fields
