import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedTimeBlockTame

/-! The exact time-block defect vanishes uniformly at any lower
admissible order supported by a fixed higher acceleration cap. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

theorem eventually_carrierDividedRescaledNorm_tail_small {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (Q : ℝ) {r m : ℕ} (hr : r < m)
    {E η : ℝ} (_hE : 0 ≤ E) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ f : CylinderL2,
      carrierDividedRescaledNorm ε Q m f ≤ ENNReal.ofReal E →
      carrierDividedRescaledNorm ε Q r (f - cylinderCut n f) ≤ ENNReal.ofReal η := by
  let U := E / (η * ε^2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop U] with n hn
  intro f hf
  have hF : carrierDividedRescaledNorm ε Q (r+1) f ≤ ENNReal.ofReal E :=
    (carrierDividedRescaledNorm_order_mono ε Q hr f).trans hf
  have hp : 0 < ε^2 * (1 + (n : ℝ)^2) := by positivity
  have hN : U ≤ 1 + (n : ℝ)^2 := hn.le.trans (by nlinarith only [sq_nonneg ((n : ℝ) - 1/2)])
  have hD : E ≤ η * (ε^2 * (1 + (n : ℝ)^2)) := by
    have h := (div_le_iff₀ (show 0 < η * ε^2 by positivity)).mp hN
    exact h.trans_eq (by ring)
  have hReal : (ε^2 * (1 + (n : ℝ)^2))⁻¹ * E ≤ η := by
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hp).mpr hD
  calc
    _ ≤ ENNReal.ofReal ((ε^2 * (1 + (n : ℝ)^2))⁻¹) * ENNReal.ofReal E := by
      simpa only [pow_one] using
        (carrierDividedRescaledNorm_sub_cut_le_reserve hε hε₁ Q r 1 n f).trans
          (mul_le_mul' le_rfl hF)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
      exact ENNReal.ofReal_le_ofReal hReal

set_option maxHeartbeats 1000000 in
/-- At fixed scale the actual compression defect tends to zero in
ordinary order 2*m, uniformly over inputs with a bounded divided
norm at any higher order. The coefficient and input may depend on the
cutoff. The small time-block coefficient condition is uniform in it. -/
theorem exists_eventually_carrierTimeBlock_defect_le {m p : ℕ} (hm : 3 ≤ m) (hp : m < p) :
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
      ∀ f : CylinderL2, cylinderRealityReflection f = f →
        carrierDividedRescaledNorm ε Q p f ≤ ENNReal.ofReal E →
        carrierDividedRescaledNorm ε Q m
          (Ring.inverse (cylinderTimeBlock n a) (cylinderCut n (f + cylinderConvolution a f)) -
            cylinderCut n f) ≤ ENNReal.ofReal η := by
  obtain ⟨C,hC,hInv⟩ := exists_carrierDividedRescaledNorm_timeBlock_tame hm
  refine ⟨C,hC,?_⟩
  intro ε hε hε₁ Q B H E η hB hH hE hη hs
  let D : ℝ := 2 * C * (B + H * ε^(-3/2 : ℝ))
  let d : ℝ := η / (1+D)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd : 0 < d := div_pos hη (by positivity)
  have hDle : D*d ≤ η := by
    calc
      _ ≤ (1+D)*d := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ = η := by unfold d; field_simp
  filter_upwards [eventually_carrierDividedRescaledNorm_tail_small hε hε₁ Q hp hE hd]
    with n hn
  intro a da ha hda har hdar hBa hBda hHa hHda f hf hF
  have hHi := hn f hF
  have hLo := (carrierDividedRescaledNorm_order_mono ε Q (by omega : 2 ≤ m) _).trans hHi
  obtain ⟨_,hDefect⟩ := hInv hε hε₁ Q n a da hB hH ha hs hda har hdar hBa hBda hHa hHda
  refine (hDefect f hf hd.le hd.le hHi hLo).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = D*d := by dsimp only [D]; ring
    _ ≤ η := hDle

end QG.Scalar.Geometry.AuxiliaryPrice
