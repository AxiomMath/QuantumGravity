import QG.Scalar.Scattering.Shifts.HardShiftEnergyBand
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The squared inverse marked-radius price in the physical cone measure.
On a lower active energy dyad its entire radius integral is logarithmic. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

theorem hardShift_leg_inverseSquare (h : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ q in {q : Space3 | ‖q‖ ∈ Icc a b},
      ENNReal.ofReal ((h / ‖q‖)^2) ∂occupationLegMeasure) =
      solid univ * ENNReal.ofReal (h^2 / ((2*Real.pi)^3 * 2) * Real.log (b/a)) := by
  let C : ℝ := (2 * Real.pi)^3 * 2
  let P : Set Space3 := {q | ‖q‖ ∈ Icc a b}
  let w : Space3 → ℝ≥0∞ := fun q => ENNReal.ofReal (legMeasure q)
  let H : Space3 → ℝ≥0∞ := fun q => ENNReal.ofReal ((h / ‖q‖)^2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hP : MeasurableSet P := continuous_norm.measurable measurableSet_Icc
  have hw : Measurable w := measurable_occupationLegWeight
  have hH : Measurable H := ENNReal.measurable_ofReal.comp (by fun_prop)
  change ∫⁻ q in P, H q ∂occupationLegMeasure = solid univ * ENNReal.ofReal (h^2 / C * Real.log (b/a))
  rw [← lintegral_indicator hP, occupationLegMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hw (hH.indicator hP),
    lintegral_momentum_polar (hw.mul (hH.indicator hP))]
  have hI : ∀ n : Angle,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2) *
        (w (r • n.val) * P.indicator H (r • n.val))) =
      ∫⁻ r in Icc a b, ENNReal.ofReal (h^2 / C * r⁻¹) := by
    intro n
    rw [← lintegral_indicator measurableSet_Icc,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
      have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
      have hrn : ‖r • n.val‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one]
      have hi : r • n.val ∈ P ↔ r ∈ Icc a b := by
        change ‖r • n.val‖ ∈ Icc a b ↔ r ∈ Icc a b
        rw [hrn]
      by_cases hb : r ∈ Icc a b
      · rw [indicator_of_mem hb, indicator_of_mem (hi.mpr hb)]
        unfold w H legMeasure
        rw [hrn, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (C * r)⁻¹),
          ← ENNReal.ofReal_mul (sq_nonneg r)]
        congr 1
        field_simp [hC.ne', hr.ne']
      · simp only [indicator_of_notMem hb, indicator_of_notMem (not_congr hi |>.mpr hb), mul_zero]
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
        indicator_of_notMem (show r ∉ Icc a b from fun hb => hr (ha.trans_le hb.1))]
  change (∫⁻ n : Angle, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2) *
    (w (r • n.val) * P.indicator H (r • n.val)) ∂volume ∂solid) = _
  rw [lintegral_congr hI]
  rw [lintegral_const, mul_comm]
  congr 1
  have hcont : ContinuousOn (fun r : ℝ => r⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ (fun r hr => (ha.trans_le hr.1).ne')
  have hint := hcont.integrableOn_Icc (μ := volume) |>.const_mul (h^2 / C)
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_const_mul, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]
  · filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc a b))] with r hr
    exact mul_nonneg (div_nonneg (sq_nonneg h) hC.le)
      (inv_nonneg.mpr (ha.trans_le hr.1).le)

/-- The physical marked radius on each active dyad lies in the explicit
annulus whose squared inverse-radius price occurs in the Schur estimate. -/
theorem hardShiftMask_dyadic_radius (c : Constants) {B h : ℝ} (hB : 0 < B) (hh : 0 < h)
    {k : Shell 3} (hk : massShell k) (hm : hardShiftMask c B (arguments k) ≠ 0)
    (he : energy k ∈ Icc h (2*h)) :
    radius k ∈ Icc (h * (h/c.mass)^6) (2*h * (2*h/c.mass)^4) := by
  have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have he₀ := hh.trans_le he.1
  have hp : arguments k ∈ positiveWindow := ⟨he₀, hk.2, norm_pos_iff.mpr (hk.1 2)⟩
  obtain ⟨_, _, hl, hu⟩ := hardShiftMask_support c hB ⟨subset_tsupport _ hm, hp⟩
  change (energy k / c.mass)^6 ≤ radius k / energy k at hl
  change radius k / energy k ≤ (energy k / c.mass)^4 at hu
  have hlo := he.1
  have hup := he.2
  constructor
  · calc
      _ ≤ energy k * (energy k/c.mass)^6 := by gcongr
      _ ≤ radius k := by rw [mul_comm]; exact (le_div_iff₀ he₀).mp hl
  · calc
      _ ≤ energy k * (energy k/c.mass)^4 := by rw [mul_comm]; exact (div_le_iff₀ he₀).mp hu
      _ ≤ _ := by gcongr

theorem hardShift_dyadic_radius_log (c : Constants) {h : ℝ} (hh : 0 < h) :
    Real.log ((2*h * (2*h/c.mass)^4) / (h * (h/c.mass)^6)) =
      Real.log 32 - 2 * Real.log (h/c.mass) := by
  have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hq : 0 < h/c.mass := div_pos hh hc
  rw [show (2*h * (2*h/c.mass)^4) / (h * (h/c.mass)^6) = 32 / (h/c.mass)^2 by
    field_simp [hh.ne', hc.ne']
    ring]
  rw [Real.log_div (by norm_num) (pow_ne_zero _ hq.ne'), Real.log_pow]
  norm_num

end QG.Scalar.Scattering
