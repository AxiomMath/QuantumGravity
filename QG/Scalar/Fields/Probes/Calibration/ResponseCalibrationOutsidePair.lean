import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideRow

/-! Absolute integration of a five-leg form against the physical outside pair. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Classical

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition
open private regularIntegralMul_le_sqrt from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier

/-- The pointwise form price integrates using only the squared masses of
its two outside rows. The two roots use the same spin coordinate in each
summand and the original position measure. -/
theorem responseCalibration_integrateOutsidePair {H : Hilbert}
    {U V : Spins 1 → Space3 → H.E} {F : Spins 1 → Space3 → ℂ} {D : ℝ}
    (hD : 0 ≤ D) (hU : ∀ i, MemLp (U i) 2 volume) (hV : ∀ i, MemLp (V i) 2 volume)
    (hF : ∀ i, AEStronglyMeasurable (F i) volume)
    (hForm : ∀ i, ∀ᵐ b ∂volume, ‖F i b‖ ≤ D * (‖U i b‖ * ‖V i b‖)) :
    (∀ i, Integrable (F i)) ∧
      ‖∑ i : Spins 1, ∫ b, F i b‖ ≤
        D * Real.sqrt (∑ i : Spins 1, ∫ b, ‖U i b‖ ^ 2) *
          Real.sqrt (∑ i : Spins 1, ∫ b, ‖V i b‖ ^ 2) := by
  let X (i : Spins 1) := ∫ b, ‖U i b‖ ^ 2
  let Y (i : Spins 1) := ∫ b, ‖V i b‖ ^ 2
  have hdom (i : Spins 1) : Integrable (fun b => D * (‖U i b‖ * ‖V i b‖)) :=
    ((hU i).norm.integrable_mul (hV i).norm).const_mul D
  have hI (i : Spins 1) : Integrable (F i) := (hdom i).mono' (hF i) (hForm i)
  refine ⟨hI, ?_⟩
  have hLe (i : Spins 1) : ‖∫ b, F i b‖ ≤ D * (Real.sqrt (X i) * Real.sqrt (Y i)) := by
    refine (norm_integral_le_integral_norm (F i)).trans ?_
    calc
      _ ≤ ∫ b, D * (‖U i b‖ * ‖V i b‖) := integral_mono_ae (hI i).norm (hdom i) (hForm i)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (regularIntegralMul_le_sqrt (hU i).norm (hV i).norm
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) hD
  calc
    _ ≤ ∑ i : Spins 1, ‖∫ b, F i b‖ := norm_sum_le _ _
    _ ≤ ∑ i : Spins 1, D * (Real.sqrt (X i) * Real.sqrt (Y i)) := Finset.sum_le_sum fun i _ => hLe i
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _
        (fun i => integral_nonneg fun b => sq_nonneg ‖U i b‖)
        (fun i => integral_nonneg fun b => sq_nonneg ‖V i b‖)) hD

/-- Insert the physical annular Plancherel price at the two endpoint total
occupations, keeping both original exact annular counts. -/
theorem responseCalibration_integratePhysicalOutsidePair {H : Hilbert} (S : Sectors H)
    (m n K K' : ℕ) {hbar s r : ℝ} (hh : 0 < hbar) (hs : 0 < s) (hr : 0 < r)
    {B : Set Space3} (hB : MeasurableSet B) (x y : H.E)
    (hx : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {(K : ℝ)} x = x)
    (hy : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {(K' : ℝ)} y = y)
    {F : Spins 1 → Space3 → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hF : ∀ i, AEStronglyMeasurable (F i) volume)
    (hForm : ∀ i, ∀ᵐ b ∂volume, ‖F i b‖ ≤ D *
      (‖responseCalibrationOutsideRow S m hh.le hs hr.le hB x i b‖ *
        ‖responseCalibrationOutsideRow S n hh.le hs hr.le hB y i b‖)) :
    (∀ i, Integrable (F i)) ∧
      ‖∑ i : Spins 1, ∫ b, F i b‖ ≤
        D * Real.sqrt ((2 * hbar * (min 1 s⁻¹ * s) / r^2) * K *
          (sectorInner (S.wave (1+m) x) (S.wave (1+m) x)).re) *
        Real.sqrt ((2 * hbar * (min 1 s⁻¹ * s) / r^2) * K' *
          (sectorInner (S.wave (1+n) y) (S.wave (1+n) y)).re) := by
  have hX := responseCalibration_outsideRow_sector_sq_le S m K hh hs hr hB x hx
  have hY := responseCalibration_outsideRow_sector_sq_le S n K' hh hs hr hB y hy
  obtain ⟨hInt, hbound⟩ := responseCalibration_integrateOutsidePair hD hX.1 hY.1 hF hForm
  exact ⟨hInt, hbound.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hX.2) hD) (Real.sqrt_le_sqrt hY.2)
    (Real.sqrt_nonneg _) (mul_nonneg hD (Real.sqrt_nonneg _)))⟩

end QG.Scalar.Fields
