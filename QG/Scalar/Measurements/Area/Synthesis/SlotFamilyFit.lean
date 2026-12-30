import QG.Scalar.Measurements.Area.Synthesis.SlotFamilyGeometry
import QG.Scalar.Measurements.Area.Synthesis.SlotFamilyRates
import QG.Scalar.Measurements.Area.Exterior.Difference

/-! From exact radial moment matching to the exterior configuration
needed for the single-slot fit. -/

noncomputable section

open Filter Finset QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open QG.Scalar.Records (degreeLines mem_degreeLines)
open QG.Scalar.Measurements.Area.LowBlock QG.Scalar.Measurements.Area.Exterior
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

set_option maxHeartbeats 1200000

theorem eventually_slot_exterior_fit (c : Constants) (I : Band) :
    ∀ᶠ a : ℝ in atTop, ∀ R ≥ a^100, ∀ y z : realFrameSpace,
      let β := lowRadius R
      let m := ⌈a^8⌉₊
      ‖y‖ ≤ 1 → whiteInfraredCut a y = y →
      ‖z‖ ≤ Real.exp (((m : ℝ)+5/4)*R) → whiteInfraredCut β z = z →
      (∀ j, a < (j.degree : ℝ) → whiteRadialEquiv y j = 0 ∧ whiteRadialEquiv z j = 0) →
      (∀ j, ∀ t ≤ m, ⟪radialMoment a t, whiteRadialEquiv y j⟫_ℝ =
        ⟪radialMoment β t, whiteRadialEquiv z j⟫_ℝ) →
      ∃ v : whiteExteriorSpace c I true,
        ‖v.val + z - y‖ ≤ Real.exp (-a^5) ∧ ‖v.val‖ ≤ Real.exp (4*a^8*R) := by
  let B := max 0 (2*I.B+|2*I.center|)
  obtain ⟨C, hC, hDifference⟩ := exists_exterior_fittedDifference B (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_ge_atTop B,
    slot_family_poly_exp (C*Real.sqrt 18) 1] with a ha hBa hCexp R hR y z
  intro β m hy hyCut hz hzCut hHigh hMom
  have ha₁ : 1 ≤ a := by linarith only [ha]
  have ha₀ : 0 ≤ a := zero_le_one.trans ha₁
  let s := degreeLines ⌊a⌋₊
  obtain ⟨h₁, h₂, h₃⟩ := slot_family_difference_scales ha hR hBa
  obtain ⟨v, hv, hFit⟩ := hDifference c I R a m ⌊a⌋₊ s y z (le_max_right _ _)
    ha₁ h₁ h₂ h₃ hyCut hzCut (by
      intro j hj
      apply hHigh j
      have hj' : ⌊a⌋₊ + 1 ≤ j.degree := Nat.succ_le_of_lt
        (lt_of_not_ge (mt (mem_degreeLines _ _).mpr hj))
      exact (Nat.lt_floor_add_one a).trans_le (by exact_mod_cast hj')) (by
      intro j hj
      exact ⟨(mem_degreeLines _ _).1 hj, (slot_radial_norm_le y j).trans hy,
        (slot_radial_norm_le z j).trans hz, hMom j⟩)
  have hCard : Real.sqrt (s.card : ℝ) ≤ Real.sqrt 18 * a := by
    calc
      _ ≤ Real.sqrt (18*a^2) := Real.sqrt_le_sqrt (slot_degreeLines_card ha₁)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 18), Real.sqrt_sq ha₀]
  have hSmall : ‖v + z - y‖ ≤ Real.exp (-a^5) := by
    rw [show v + z - y = v - (y - z) by abel]
    refine hFit.trans (slot_family_fit_rate ha ?_)
    rw [pow_one] at hCexp
    exact (mul_le_mul_of_nonneg_left hCard hC.le).trans (by rwa [mul_assoc] at hCexp)
  refine ⟨⟨v, hv⟩, hSmall, ?_⟩
  have hEq : v = (v + z - y) + (y - z) := by abel
  calc
    ‖v‖ ≤ ‖v + z - y‖ + (‖y‖ + ‖z‖) := by
      conv_lhs => rw [hEq]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _ ≤ Real.exp (-a^5)+1+Real.exp (((m : ℝ)+5/4)*R) := by
      linarith only [hSmall, hy, hz]
    _ ≤ Real.exp (4*a^8*R) := (slot_family_coeff_budget ha hR).2.2

end QG.Scalar.Measurements.Area.Synthesis
