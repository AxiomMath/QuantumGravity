import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw
import QG.Scalar.Scattering.Shifts.HardShiftReverseDensity

/-! Exact mass of the angular bump on the physical rest sphere. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift
open private poleCosine poleCosine_measurable cosineDensity poleCosine_push
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw
open private reverse_cap_integral_pos from QG.Scalar.Scattering.Shifts.HardShiftReverseDensity

private theorem lateSpatial_cap_at {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (u : Angle) :
    (∫ z, capBump τ u.val z ∂phaseTwo) =
      (1 / (16 * Real.pi) * (∫ r in (0 : ℝ)..1, expNegInvGlue r)) * τ^2 := by
  let f (r : ℝ) := expNegInvGlue (1 - (1 - r) / τ^2)
  have hf : Continuous f := (expNegInvGlue.contDiff (n := 0)).continuous.comp (by fun_prop)
  have hMap := integral_map (μ := phaseTwo) (poleCosine_measurable u).aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [poleCosine_push, cosineDensity, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num)] at hMap
  have hτ₂ : 0 < τ^2 := sq_pos_of_pos hτ.1
  have hLower : (-1 : ℝ) ≤ 1 - τ^2 := by
    have h : τ^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hτ.1.le hτ.2 2
    linarith only [h]
  have hZero : (∫ r in (-1 : ℝ)..(1 - τ^2), f r) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hLower] at hr
    apply expNegInvGlue.zero_of_nonpos
    apply sub_nonpos.mpr ((le_div_iff₀ hτ₂).mpr _)
    linarith only [hr.2]
  have hScale : (∫ r in (1 - τ^2)..1, f r) =
      τ^2 * (∫ r in (0 : ℝ)..1, expNegInvGlue r) := by
    have hStart : 1 + (1 - τ^2 - 1) / τ^2 = 0 := by
      rw [show 1 - τ^2 - 1 = -(τ^2) by ring, neg_div, div_self hτ₂.ne', add_neg_cancel]
    simp_rw [f, show ∀ r : ℝ, 1 - (1-r) / τ^2 = 1 + (r-1) / τ^2 from fun r => by ring]
    rw [intervalIntegral.integral_comp_sub_right (fun r : ℝ => expNegInvGlue (1 + r / τ^2)) 1,
      intervalIntegral.integral_comp_add_div expNegInvGlue hτ₂.ne' 1, smul_eq_mul]
    simp only [hStart, sub_self, zero_div, add_zero]
  calc
    _ = 1 / (16 * Real.pi) * (∫ r in (-1 : ℝ)..1, f r) := hMap.symm
    _ = _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) (1-τ^2))
        (hf.intervalIntegrable (1-τ^2) 1), hZero, zero_add, hScale]
      ring

/-- The physical angular denominator is a positive constant times the
squared cap parameter, independently of its unit axis. -/
theorem late_spatial_cap :
    ∃ C > (0 : ℝ), ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ v : Space3, ‖v‖ = 1 →
      (∫ z, capBump τ v z ∂phaseTwo) = C*τ^2 := by
  let u : Angle := ⟨axis 0, by simp [axis]⟩
  let C := ∫ z, capBump 1 u.val z ∂phaseTwo
  refine ⟨C, reverse_cap_integral_pos 1 u, ?_⟩
  have hC : C = 1 / (16 * Real.pi) * (∫ r in (0 : ℝ)..1, expNegInvGlue r) := by
    simpa only [one_pow, mul_one] using
      lateSpatial_cap_at (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) u
  intro τ hτ v hv
  let w : Angle := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  change (∫ z, capBump τ w.val z ∂phaseTwo) = C*τ^2
  rw [hardShift_capIntegral_eq τ w u, hC]
  exact lateSpatial_cap_at hτ u

end QG.Scalar.Scattering
