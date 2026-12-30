import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularRow
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMarkedCount

/-! Sharp count data for the original post-removal endpoint states. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

/-- After the full endpoint energy cut and the marked outside removal,
the total count is the original count minus one, the active annular
count drops by one, and each prescribed disjoint band keeps its count. -/
theorem installedPositionOutside_sharpCounts {j : ℕ}
    (c : Constants) (B : Assignment j) (r D : ℝ) (hr : 0 ≤ r)
    {H : Hilbert} (S : Sectors H) (m n : ℕ) (mark : Option Bool)
    (x : H.E) (d : Spins 1) (b : Space3) (s : ℕ)
    (hx : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus (radius B.1))
      (responseCalibration_outsideAnnulus_measurable (radius B.1))).spectral S).P {((s+1 : ℕ) : ℝ)} x = x) :
    let P := responseCalibrationRowCut S c r D
    let y := installedPositionOutside c B r S m n hr mark (P x) d b
    countNumberSector S (n+m) y = y ∧
    ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus (radius B.1))
      (responseCalibration_outsideAnnulus_measurable (radius B.1))).spectral S).P {(s : ℝ)} y = y ∧
    ∀ {U : Set Space3} (hU : MeasurableSet U)
      (_ : Disjoint (responseCalibrationOutsideAnnulus (radius B.1)) U) (t : ℕ),
      ((relativeEntry_countBandNumber U hU).spectral S).P {(t : ℝ)} x = x →
      ((relativeEntry_countBandNumber U hU).spectral S).P {(t : ℝ)} y = y := by
  intro P y
  refine ⟨responseCalibration_outsideMarkedRow_total S (n+m) c (radius_pos B.1) hr
    (unitBand_measurable j) mark (P x) d b, ?_⟩
  constructor
  · exact responseCalibration_outsideMarkedRow_active_count S (n+m) c (radius_pos B.1) hr
      (unitBand_measurable j) mark (P x) d b s
      (responseCalibration_rowCut_preserves_count S c r D (responseCalibration_outsideAnnulus_measurable _)
        (s+1) x hx)
  · intro U hU hDisjoint t ht
    exact responseCalibration_outsideMarkedRow_spectator_count S (n+m) c (radius_pos B.1) hr
      (unitBand_measurable j) mark (P x) d b hU hDisjoint t
      (responseCalibration_rowCut_preserves_count S c r D hU t x ht)

end QG.Scalar.Scattering.ParticleCalibration
