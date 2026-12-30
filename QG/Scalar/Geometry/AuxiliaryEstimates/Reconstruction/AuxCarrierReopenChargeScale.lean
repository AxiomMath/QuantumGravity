import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenChargeComparison
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-! Scale the charge change on the same physical slices as the developed offer. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private tendsto_weakScale_power
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass
open private massValues massRates from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenChargeComparison

/-- For the physical ADM slices at the offer and restart, the developed
rate and increment budgets imply the cubic charge change and preserve a
quadratic bound on the new charge. The constants precede the slices and
the carrier scale. -/
theorem eventually_carrier_charge_comparison_scaled (c : Constants)
    {C B α δ : ℝ} (hC : 0 ≤ C)
    (hgap : 3 * α ≤ δ) (hα' : α < 1/6) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop,
      ∀ (Z F : Development) (t τ : ℝ),
      let X := S ^ α * weakScale S
      let u := fun x => (noShiftValues (massValues c Z t x) 0).coords
      let v := fun x => (noShiftValues (massValues c F τ x) 0).coords
      let d := fun i x => (massRates c Z t x).entry i
      let e := fun i x => (massRates c F τ x).entry i
      CarrierChargeSlice c Z t → CarrierChargeSlice c F τ →
      Continuous u → Continuous v →
      (∀ x, u x ∈ Metric.ball flatBulkCoords r ∧ v x ∈ Metric.ball flatBulkCoords r) →
      (∀ x, ‖v x - u x‖ ≤ C * X ^ 2) →
      (∀ i, MemLp (d i) 2 volume ∧ lpNorm (d i) 2 volume ≤ C * X) →
      (∀ i, MemLp (e i) 2 volume ∧ lpNorm (e i) 2 volume ≤ C * X) →
      (∀ i, lpNorm (e i - d i) 2 volume ≤ C * X ^ 2) →
      ∀ p, Lab.EndCharge c Z t p → ‖p‖ ≤ B * weakScale S ^ 2 →
        ∃ q, Lab.EndCharge c F τ q ∧ ‖q‖ ≤ (B + K) * weakScale S ^ 2 ∧
          |q.1 - p.1| ≤ K * weakScale S ^ 3 * S ^ δ ∧
          ‖q - p‖ ≤ K * weakScale S ^ 3 * S ^ (3 * α : ℝ) := by
  obtain ⟨r,K,hr,hK,hCompare⟩ := exists_carrier_charge_comparison c
  let D := 2 * K * (C ^ 3 + 2 * C ^ 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨r,D,hr,hD,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_weakScale_power (b := α) (by linarith)).eventually_le_const zero_lt_one,
    (tendsto_weakScale_power (b := 3 * α) (by linarith)).eventually_le_const zero_lt_one]
    with S hS hX hSmall
  intro Z F t τ X u v d e hZ hF hu hv hBall hDiff hd he hΔ p hp hpB
  have hμ := weakScale_nonneg hS
  have hX₀ : 0 ≤ X := mul_nonneg (Real.rpow_nonneg (by linarith) _) hμ
  have hε : 0 ≤ C * X ^ 2 := by positivity
  obtain ⟨q,hq,hm,hP⟩ := hCompare Z F t τ hZ hF hε hu hv hBall hDiff hd he hΔ p hp
  have hBudget :
      C * X ^ 2 * (C * X) ^ 2 + (C * X ^ 2) * (C * X + C * X) ≤
        (C ^ 3 + 2 * C ^ 2) * X ^ 3 := by
    have hX₃ : 0 ≤ X ^ 3 := pow_nonneg hX₀ _
    have h := mul_le_mul_of_nonneg_left (show X ≤ 1 from hX) hX₃
    have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hC 3)
    linear_combination (norm := (ring_nf; norm_num)) h'
  have hPX : ‖q - p‖ ≤ D * X ^ 3 := by
    exact hP.trans <| by
      change _ ≤ 2 * K * (C ^ 3 + 2 * C ^ 2) * X ^ 3
      rw [mul_assoc (2 * K)]
      exact mul_le_mul_of_nonneg_left hBudget (by positivity)
  have hPow : X ^ 3 = weakScale S ^ 3 * S ^ (3 * α : ℝ) := by
    dsimp [X]
    rw [mul_pow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ S)]
    push_cast
    rw [mul_comm α, mul_comm (S ^ (3 * α : ℝ))]
  have hQuad : X ^ 3 ≤ weakScale S ^ 2 := by
    rw [hPow, show weakScale S ^ 3 * S ^ (3 * α : ℝ) =
      weakScale S ^ 2 * (S ^ (3 * α : ℝ) * weakScale S) by ring]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hSmall (sq_nonneg (weakScale S))
  refine ⟨q,hq,?_,?_,?_⟩
  · calc
      ‖q‖ ≤ ‖q - p‖ + ‖p‖ := by
        simpa only [sub_add_cancel] using norm_add_le (q - p) p
      _ ≤ D * weakScale S ^ 2 + B * weakScale S ^ 2 :=
        add_le_add (hPX.trans (mul_le_mul_of_nonneg_left hQuad hD)) hpB
      _ = _ := by ring
  · have h₀ : |q.1 - p.1| ≤ ‖q - p‖ := by
      change ‖(q - p).1‖ ≤ ‖q - p‖
      exact norm_fst_le _
    refine (h₀.trans hPX).trans ?_
    rw [hPow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS hgap)
      (mul_nonneg hD (pow_nonneg hμ 3))
  · simpa only [hPow, mul_assoc] using hPX

end QG.Scalar.Geometry.AuxiliaryPrice
