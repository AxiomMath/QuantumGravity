import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierTimeBlockConvergence

/-! The exact top-order time-block defect separates into the pointwise
small coefficient times the instantaneous acceleration and a lower
order error uniform over the bootstrap ball. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxHeartbeats 1000000 in
theorem exists_eventually_carrierTimeBlock_topDefect_le {m : ℕ} (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ)
      {B H E η : ℝ}, 0 ≤ B → 0 ≤ H → 0 ≤ E → 0 < η →
      C * (B + H * ε ^ (-3/2 : ℝ)) ≤ 1/2 →
      ∀ᶠ n : ℕ in atTop, ∀ (a : CylinderL1) (da : Axis → CylinderL1),
      ‖a‖ < 1 →
      (∀ i, ⇑(da i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i a) →
      ((fun p => a (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (a p)) →
      (∀ i, ModeConjugateSymmetric (fun l k => da i (l,k))) →
      (∀ t x, ‖(evalMode 0 (fun l k => a (l,k)) t x).re‖ ≤ B) →
      (∀ i t x, ‖(evalMode 0 (fun l k => da i (l,k)) t x).re‖ ≤ B) →
      carrierRescaledNorm ε m (fun l k => a (l,k)) ≤ ENNReal.ofReal H →
      (∀ i, carrierRescaledNorm ε m (fun l k => da i (l,k)) ≤ ENNReal.ofReal H) →
      ∀ (f : CylinderL2) {e : ℝ}, cylinderRealityReflection f = f → 0 ≤ e →
        carrierDividedRescaledNorm ε Q m f ≤ ENNReal.ofReal E →
        carrierDividedRescaledNorm ε Q m f ≤ ENNReal.ofReal e →
        carrierDividedRescaledNorm ε Q m
          (Ring.inverse (cylinderTimeBlock n a) (cylinderCut n (f + cylinderConvolution a f)) -
            cylinderCut n f) ≤ ENNReal.ofReal (2 * C * B * e + η) := by
  obtain ⟨C,hC,hInv⟩ := exists_carrierDividedRescaledNorm_timeBlock_tame hm
  refine ⟨C,hC,?_⟩
  intro ε hε hε₁ Q B H E η hB hH hE hη hs
  let D := 2 * C * H * ε^(-3/2 : ℝ)
  let d := η / (1+D)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd : 0 < d := div_pos hη (by positivity)
  have hDle : D*d ≤ η := by
    calc
      _ ≤ (1+D)*d := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ = η := by unfold d; field_simp
  filter_upwards [eventually_carrierDividedRescaledNorm_tail_small hε hε₁ Q (by omega : 2 < m) hE hd]
    with n hn
  intro a da ha hda har hdar hBa hBda hHa hHda f e hf he hF hInstant
  have hHi : carrierDividedRescaledNorm ε Q m (f - cylinderCut n f) ≤ ENNReal.ofReal e := by
    simpa only [Nat.add_zero,pow_zero,inv_one,ENNReal.ofReal_one,one_mul] using
      (carrierDividedRescaledNorm_sub_cut_le_reserve hε hε₁ Q m 0 n f).trans
        (mul_le_mul' le_rfl hInstant)
  obtain ⟨_,hDefect⟩ := hInv hε hε₁ Q n a da hB hH ha hs hda har hdar hBa hBda hHa hHda
  refine (hDefect f hf he hd.le hHi (hn f hF)).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = 2*C*B*e + D*d := by dsimp only [D]; ring
    _ ≤ _ := add_le_add_right hDle _

end QG.Scalar.Geometry.AuxiliaryPrice
