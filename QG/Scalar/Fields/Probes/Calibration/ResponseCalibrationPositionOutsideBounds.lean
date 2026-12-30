import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMarkedCut
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMarkedMeasured

/-! Absolute squared mass of the two literal outside columns. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition
open private outsideMarkedCartesian_le from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMark

/-- Every marked Fourier column is square integrable in the remaining
modes and the anchor. For a fixed endpoint sector one may bound the
annular count by the complete sector size. -/
theorem responseCalibration_outsideMarkedCartesian_sector_bound {n : ℕ}
    (c : Constants) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    {B : Set Space3} (hB : MeasurableSet B) (mark : Option Bool)
    {u : Sector (1+n)} (hu : SymmetricSector u) :
    let R := responseCalibrationOutsideMarkedCartesian c a r B mark u
    (∀ i : Spins 1, MemLp (R i) 2 ((dm n).prod volume)) ∧
    (∑ i : Spins 1, ∫ p, ‖R i p‖^2 ∂(dm n).prod volume) ≤
      (responseCalibrationMarkCost c a mark)^2 *
        ((2 * c.hbar * (min 1 a⁻¹ * a) / r^2) * (1+n : ℕ) * (sectorInner u u).re) := by
  intro R
  let C := 2 * c.hbar * (min 1 a⁻¹ * a) / r^2
  have hC : 0 ≤ C := by dsimp [C]; have := c.quantum.le; positivity
  have hm := outsideMarkedCartesian_le c ha hr hB mark hu
  have hU := responseCalibration_outsideCartesian_norm c.quantum.le ha hr hB hu
  refine ⟨hm.1, hm.2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
  rw [hU.2]
  let f (p : Modes (1+n)) := ‖u p.1 p.2‖^2
  have hf : Integrable f (dm (1+n)) := (sector_memLp hu).integrable_norm_pow (by decide)
  have hweight (k : Space3) : responseCalibrationOutsideWeight c.hbar a r B k ^ 2 ≤ C :=
    (responseCalibration_outsideWeight_sq_le c.quantum.le ha B k).trans
      (mul_le_of_le_one_right hC (by split <;> norm_num))
  have hsum (p : Modes (1+n)) :
      (∑ d, responseCalibrationOutsideWeight c.hbar a r B (p.1 d)^2) ≤ C * (1+n : ℕ) := by
    calc
      _ ≤ ∑ _ : Fin (1+n), C := Finset.sum_le_sum fun d _ => hweight (p.1 d)
      _ = _ := by simp [mul_comm]
  let W (p : Modes (1+n)) := ∑ d, responseCalibrationOutsideWeight c.hbar a r B (p.1 d)^2
  have hW : Measurable W := Finset.measurable_sum _ fun d _ =>
    ((responseCalibration_outsideWeight_measurable c.hbar a r hB).comp
      ((measurable_pi_apply d).comp measurable_fst)).pow_const 2
  have hInt : Integrable (fun p => W p * f p) (dm (1+n)) :=
    (hf.const_mul (C * (1+n : ℕ))).mono'
      (hW.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun p => by
        have hw : 0 ≤ W p := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hsum p) (sq_nonneg _))
  change (∫ p, W p * f p ∂dm (1+n)) ≤ C * (1+n : ℕ) * (sectorInner u u).re
  rw [← sector_integral_sq hu, ← integral_const_mul]
  exact integral_mono hInt (hf.const_mul _) fun p =>
    mul_le_mul_of_nonneg_right (hsum p) (sq_nonneg _)

end QG.Scalar.Fields
