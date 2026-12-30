import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenMassPrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstWaitCharge

/-! Compare the charge readouts at the physical offer and restart dates. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Canonical.ProperChange
open private carrierFour_norm_le
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstWaitCharge

/-- Spatial regularity, constraints, and the surface input for the actual
charge calculation on an endpoint of a flight. -/
structure CarrierChargeSlice (c : Constants) (Z : Development) (t : ℝ) : Prop where
  constrained : SliceConstrained c (sliceData c Z t)
  metric : MatSmooth 2 (Lab.sliceMetric Z t)
  metric_symm : ∀ x, (Lab.sliceMetric Z t x).IsSymm
  metric_det : ∀ x, 0 < (Lab.sliceMetric Z t x).det
  momentum : MatSmooth 1 (Lab.sliceMomentum c Z t)
  momentum_symm : ∀ x, (Lab.sliceMomentum c Z t x).IsSymm
  end_flux : Tendsto (surfaceFlux (excessFlux (Lab.sliceMetric Z t))) atTop (𝓝 0)

private def massValues (c : Constants) (Z : Development) (t : ℝ) (x : Space3) :=
  densityValues c (sliceFields c (sliceData c Z t)) slicePotentials slicePotentials x

private def massRates (c : Constants) (Z : Development) (t : ℝ) (x : Space3) :=
  densityRates c (sliceFields c (sliceData c Z t)) slicePotentials slicePotentials x

private theorem massRates_noShift (c : Constants) (Z : Development) (t : ℝ) (x : Space3) :
    noShiftRates (massRates c Z t x) 0 = massRates c Z t x := by
  simp [massRates, densityRates, noShiftRates, slicePotentials, partialD]
  exact ⟨rfl, rfl⟩

/-- On one pair of constrained physical slices, the restarted four-vector
is obtained from the new sphere limits, and its difference from the
original vector is controlled by the metric and rate increments. -/
theorem exists_carrier_charge_comparison (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ (Z F : Development) (t τ : ℝ) {T₀ T₁ Δ ε : ℝ},
      let u := fun x => (noShiftValues (massValues c Z t x) 0).coords
      let v := fun x => (noShiftValues (massValues c F τ x) 0).coords
      let d := fun i x => (massRates c Z t x).entry i
      let e := fun i x => (massRates c F τ x).entry i
      CarrierChargeSlice c Z t → CarrierChargeSlice c F τ →
      0 ≤ ε → Continuous u → Continuous v →
      (∀ x, u x ∈ Metric.ball flatBulkCoords r ∧ v x ∈ Metric.ball flatBulkCoords r) →
      (∀ x, ‖v x - u x‖ ≤ ε) →
      (∀ i, MemLp (d i) 2 volume ∧ lpNorm (d i) 2 volume ≤ T₀) →
      (∀ i, MemLp (e i) 2 volume ∧ lpNorm (e i) 2 volume ≤ T₁) →
      (∀ i, lpNorm (e i - d i) 2 volume ≤ Δ) →
      ∀ p, Lab.EndCharge c Z t p →
        ∃ q, Lab.EndCharge c F τ q ∧
          |q.1 - p.1| ≤ K * (ε * T₀ ^ 2 + Δ * (T₁ + T₀)) ∧
          ‖q - p‖ ≤ 2 * K * (ε * T₀ ^ 2 + Δ * (T₁ + T₀)) := by
  obtain ⟨r,K,hr,hK,hCompare⟩ := exists_reopened_bulk_mass_price c
  let C := max 10 K
  refine ⟨r,C,hr,(by norm_num : 0 ≤ (10 : ℝ)).trans (le_max_left _ _),?_⟩
  intro Z F t τ T₀ T₁ Δ ε u v d e hZ hF hε hu hv hn hDiff hd he hΔ p hp
  have hT₀ := lpNorm_nonneg.trans (hd (.inl (0,0,0))).2
  have hT₁ := lpNorm_nonneg.trans (he (.inl (0,0,0))).2
  have hΔ₀ := lpNorm_nonneg.trans (hΔ (.inl (0,0,0)))
  let A := ε * T₀ ^ 2 + Δ * (T₁ + T₀)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let B := C * A
  have hB : 0 ≤ B := mul_nonneg ((by norm_num : 0 ≤ (10 : ℝ)).trans (le_max_left _ _)) hA
  have hPrice := hCompare (massValues c Z t) (massValues c F τ)
    (massRates c Z t) (massRates c F τ) (T₀ := T₀) (T₁ := T₁) (Δ := Δ) hε hu hv hn hDiff
  simp_rw [massRates_noShift] at hPrice
  obtain ⟨hBulk₀,hBulk₁,hMass⟩ := hPrice hd he hΔ
  have hMomentum (i : Axis) := slice_translation_price c (sliceData c Z t)
    (sliceData c F τ) (T₀ := T₀) (T₁ := T₁) (Δ := Δ) hd he (fun j => hΔ j) i
  let m₀ := ∫ x, Energy.bulk c (sliceFields c (sliceData c Z t)) slicePotentials x
  let m₁ := ∫ x, Energy.bulk c (sliceFields c (sliceData c F τ)) slicePotentials x
  let P₀ := fun i => -(∫ x, sliceTranslationDensity (sliceData c Z t) i x)
  let P₁ := fun i => -(∫ x, sliceTranslationDensity (sliceData c F τ) i x)
  have hp₀ : Lab.EndCharge c Z t (m₀,WithLp.toLp 2 P₀) :=
    slice_endCharge c Z t hZ.constrained hZ.metric hZ.metric_symm hZ.metric_det hZ.momentum
      hZ.momentum_symm (by
        convert hBulk₀ using 1
        exact funext (slice_bulk_eq_ratePair c (sliceData c Z t)))
      (fun i => (hMomentum i).1) hZ.end_flux
  have hp₁ : Lab.EndCharge c F τ (m₁,WithLp.toLp 2 P₁) :=
    slice_endCharge c F τ hF.constrained hF.metric hF.metric_symm hF.metric_det hF.momentum
      hF.momentum_symm (by
        convert hBulk₁ using 1
        exact funext (slice_bulk_eq_ratePair c (sliceData c F τ)))
      (fun i => (hMomentum i).2.1) hF.end_flux
  have hm : |m₁-m₀| ≤ B := by
    rw [show m₁ = ∫ x, canonicalBulkPart c (massValues c F τ x) (massRates c F τ x)
      from integral_congr_ae (.of_forall (slice_bulk_eq_ratePair c (sliceData c F τ)))]
    rw [show m₀ = ∫ x, canonicalBulkPart c (massValues c Z t x) (massRates c Z t x)
      from integral_congr_ae (.of_forall (slice_bulk_eq_ratePair c (sliceData c Z t)))]
    exact hMass.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)
  have hP (i : Axis) : |P₁ i - P₀ i| ≤ B := by
    dsimp only [P₁,P₀]
    rw [neg_sub_neg, abs_sub_comm]
    refine (hMomentum i).2.2.trans ?_
    calc
      _ ≤ C * (Δ * (T₁ + T₀)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ B := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg hε (sq_nonneg _))) ((by norm_num : 0 ≤ (10 : ℝ)).trans (le_max_left _ _))
  rw [hp.unique hp₀]
  refine ⟨(m₁,WithLp.toLp 2 P₁),hp₁,hm,?_⟩
  have hsub : ((m₁,WithLp.toLp 2 P₁) : QG.ScalarModel.Four) - (m₀,WithLp.toLp 2 P₀) =
      (m₁ - m₀,WithLp.toLp 2 (fun i => P₁ i - P₀ i)) := rfl
  rw [hsub]
  simpa only [B, mul_assoc] using carrierFour_norm_le hB hm hP

end QG.Scalar.Geometry.AuxiliaryPrice
