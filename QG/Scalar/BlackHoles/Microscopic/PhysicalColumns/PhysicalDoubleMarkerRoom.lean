import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalDoubleMarkerMount

/-! Both the original filling and the auxiliary recoil fit the original cut. -/

noncomputable section
open Filter QG.ScalarModel QG.Scalar.Laboratory

namespace QG.Scalar.Microscopic.PhysicalDoubleMarkerMount

open QG.Canonical.BodyPlacement (nearestScale)
open PhysicalFillingGeometry (scale)
open PhysicalFillingLevelReads (Input)
open PhysicalLocalizedFillingPrice (windowWidth momentumBudget)
open PhysicalCopyTrueMarker (dilation dilation_bounds referenceRadius referenceScale_eq)
open private eventual_reference from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerInterior
open private nearestScale_div_tendsto from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorNativeLower

variable {c : Constants} {x : Realized c} {b : QG.ScalarModel.BH.Radius}
  {p : QG.ScalarModel.BH.Body.Calibration b} {τ rate count ext : ℝ} {bound : ℕ → ℝ}

private theorem tendsto_scale : Tendsto nearestScale atTop atTop := by
  apply tendsto_atTop_mono' atTop
    (PhysicalCopyTrueMarker.nearestScale_bounds.mono fun _ h => h.1)
  exact tendsto_id.atTop_div_const (by norm_num)

private theorem eventually_sum_small (hτ : 0 < τ) : ∀ᶠ a : ℝ in atTop,
    2 * a ^ (-1+τ/2:ℝ) + a ^ (-1+4*τ/5:ℝ) ≤ a ^ (-1+τ:ℝ)/16 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (half_pos hτ)).eventually_ge_atTop (64:ℝ),
    (tendsto_rpow_atTop (div_pos hτ (by norm_num : (0:ℝ) < 5))).eventually_ge_atTop (32:ℝ)]
    with a ha h₁ h₂
  have hEq₁ : a ^ (-1+τ:ℝ) = a ^ (-1+τ/2:ℝ) * a ^ (τ/2:ℝ) := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  have hEq₂ : a ^ (-1+τ:ℝ) = a ^ (-1+4*τ/5:ℝ) * a ^ (τ/5:ℝ) := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  have hFirst : 64 * a ^ (-1+τ/2:ℝ) ≤ a ^ (-1+τ:ℝ) := by
    rw [hEq₁, mul_comm 64]
    exact mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg ha.le _)
  have hSecond : 32 * a ^ (-1+4*τ/5:ℝ) ≤ a ^ (-1+τ:ℝ) := by
    rw [hEq₂, mul_comm 32]
    exact mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg ha.le _)
  linarith

/-- The mounted even branch uses the same total-momentum cutoff as the
one-marker branch. Its residual lies in the previously proved plateau. -/
theorem eventually_room (hτ : 0 < τ) (hτ' : τ ≤ 1/8) :
    ∀ᶠ m : ℝ in atTop, ∀ A : Input x p m τ rate count ext bound, Room A := by
  filter_upwards [eventual_reference (oneDateMarkerRadius_strict_eventually hτ'),
    tendsto_scale.eventually PhysicalSecondaryMarker.eventually_apart,
    tendsto_scale.eventually (eventually_sum_small hτ),
    tendsto_scale.eventually_gt_atTop (0:ℝ), PhysicalCopyTrueMarker.nearestScale_bounds]
    with m hG hSep hSum ha hNear A
  let a := nearestScale m
  have ha₀ : 0 < a := ha
  obtain ⟨_, _, hGuard⟩ := hG A.q A.scale_eq
  refine ⟨hGuard.le, hτ', hSep, ?_⟩
  have hHalf : a/2 ≤ m := by linarith [hNear.2]
  have hE : -1 + τ/2 ≤ 0 := by linarith
  have hWindow : windowWidth m τ ≤ 2 * a ^ (-1+τ/2:ℝ) := calc
    _ = m ^ (-1+τ/2:ℝ) := by unfold windowWidth; congr 1; ring
    _ ≤ (a/2) ^ (-1+τ/2:ℝ) :=
      Real.rpow_le_rpow_of_nonpos (half_pos ha₀) hHalf hE
    _ = a ^ (-1+τ/2:ℝ) * (2:ℝ) ^ (1-τ/2:ℝ) := by
      rw [Real.div_rpow ha₀.le (by norm_num), div_eq_mul_inv]
      rw [← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      congr 2
      ring
    _ ≤ 2 * a ^ (-1+τ/2:ℝ) := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le (by norm_num)
        (by linarith)) (Real.rpow_nonneg ha₀.le _)
  have hCoeff : (1:ℝ)/16 ≤ (16:ℝ)^(-1+τ:ℝ) := by
    calc
      _ = (16:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hBudget : a ^ (-1+τ:ℝ)/16 ≤ momentumBudget A.q τ := by
    unfold momentumBudget referenceRadius
    rw [referenceScale_eq, A.scale_eq, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) ha₀.le]
    have hD : 4 ≤ dilation A.q := (dilation_bounds A.bands.pos).1
    have hP := Real.rpow_nonneg ha₀.le (-1+τ)
    calc
      _ = 4 * ((1:ℝ)/16 * a ^ (-1+τ:ℝ))/4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul hD
        (mul_le_mul_of_nonneg_right hCoeff hP) (by positivity)
        (by positivity)) (by norm_num)
  exact (add_le_add hWindow le_rfl).trans (hSum.trans hBudget)

/-- The same mass floor supplies the actual physical triple and all
placement inputs to the literal stationary level. -/
theorem eventually_inputs (hτ : 0 < τ) (hτ' : τ ≤ 1/8) :
    ∀ᶠ m : ℝ in atTop, ∀ A : Input x p m τ rate count ext bound,
      Room A ∧ Nonempty (PhysicalSecondaryMarker.Triple x (nearestScale m) τ) := by
  filter_upwards [eventually_room (x := x) (p := p) (rate := rate) (count := count)
    (ext := ext) (bound := bound) hτ hτ',
    tendsto_scale.eventually (PhysicalSecondaryMarker.eventually_triple x hτ hτ')]
    with m hR hS A
  exact ⟨hR A, hS⟩

end QG.Scalar.Microscopic.PhysicalDoubleMarkerMount
