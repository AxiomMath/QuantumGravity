import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPeriodicSolve
import QG.Scalar.Geometry.Dirichlet.PerturbContinuity

/-! Uniform determinant control from the absolute value-mode budget. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Geometry QG.Canonical

/-- A bound on the absolute mode mass controls the physical value coordinates. -/
theorem affineCarrier_valueOffset_lt {s : ℕ} {Q t ε : ℝ} {x : Space3}
    {H : ValueIndex → ModeDensity} {z : AuxiliaryModeGraph Q} {b : ℝ≥0∞}
    {ρ : ℝ} {u : ValueIndex → ℝ} (hε : 0 < ε)
    (hH : ∀ i l, Measurable (H i l)) (hB : ∀ i, modeSourceNorm s 1 (H i) ≤ b)
    (hz : ‖z‖ ≤ ρ)
    (hsmall : ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall b ρ < ENNReal.ofReal ε)
    (hu : ∀ i, evalMode Q (affineCarrierValues s H z i) t x = (u i : ℂ)) : ‖u‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro i
  have hz' : ‖z‖ₑ ≤ ENNReal.ofReal ρ := by
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz
  have hm : modeSourceNorm s 1 (affineCarrierValues s H z i) ≤ periodicValueBall b ρ :=
    (affineCarrierValues_bound z i).trans (add_le_add (hB i) (mul_le_mul_right hz' _))
  have h := (evalMode_enorm_le (s := s) Q t x
    (fun l => (affineCarrierValues_measurable hH z i l).aestronglyMeasurable)).trans_lt
      ((mul_le_mul_right hm _).trans_lt hsmall)
  rw [hu, ← ofReal_norm, Complex.norm_real] at h
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp h

/-- A single absolute Fourier budget ensures a determinant at least one
half on every spatial point and physical phase, uniformly in the slope. -/
theorem affineCarrier_metric_det_margin :
    ∃ ε > (0 : ℝ), ∀ {s : ℕ} {Q t : ℝ} {x : Space3} {H : ValueIndex → ModeDensity}
      {z : AuxiliaryModeGraph Q} {b : ℝ≥0∞} {ρ : ℝ} {u : ValueIndex → ℝ},
      (∀ i l, Measurable (H i l)) →
      (∀ i, modeSourceNorm s 1 (H i) ≤ b) → ‖z‖ ≤ ρ →
      ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall b ρ < ENNReal.ofReal ε →
      (∀ i, evalMode Q (affineCarrierValues s H z i) t x = (u i : ℂ)) →
      1 / 2 < (perturbValues (valueCoordinateMap u)).metric.det := by
  let I : ValueCoordinates := ((fun i j => (1 : Mat3) i j), 0, 0)
  let V : (ValueIndex → ℝ) → ValueCoordinates := fun u => I + valueCoordinateMap u
  let det : (ValueIndex → ℝ) → ℝ := fun u => (perturbValues (valueCoordinateMap u)).metric.det
  have hV : Continuous V := continuous_const.add valueCoordinateMap.continuous
  have he : det = fun u => (DensityValues.ofCoords (V u)).metric.det := by
    funext u
    rfl
  have hd : Continuous det := he ▸ valueCoord_det_continuous.comp hV
  have h0 : 1 / 2 < det 0 := by norm_num [det, flatValues]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hd).mem_nhds h0)
  refine ⟨ε, hε, ?_⟩
  intro s Q t x H z b ρ u hH hB hz hsmall hu
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  exact affineCarrier_valueOffset_lt hε hH hB hz hsmall hu

end QG.Scalar.Geometry.AuxiliaryPrice
