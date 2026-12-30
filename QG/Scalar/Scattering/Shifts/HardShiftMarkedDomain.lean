import QG.Scalar.Scattering.Shifts.HardShiftSectionNorm

/-! Norm control on the canonical ordered marked section for every
screened symmetric input, including non-Borel representatives. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain

private theorem hardShift_sectorAC (n : ℕ) :
    sectorMeasure n ≪ (volume : Measure (Shell n)) :=
  withDensity_absolutelyContinuous _ _

theorem hardShiftMarked_cartesian_ordered (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {u : Sector 2} (hu : SymmetricSector (cartesian c u)) :
    Ordered (cartesian c (marked (hardShiftData c hB hsmall) u)) := by
  obtain ⟨v, huv, hv, hs, hfin, _⟩ := exists_hardShift_measurable_representative c hu
  have hc : 0 < c.mass := lt_of_lt_of_le hB (by linarith)
  have heq := hardShift_cartesian_congr c
    (marked_congr (hardShiftData c hB hsmall) ((hardShift_sectorAC 2).ae_le huv))
  have hO := hardShiftFreeMarked_cartesian_ordered c hB hsmall hc le_rfl hv hs hfin 0
  rw [hardShiftFreeMarked_zero_at_massCap c hB hsmall] at hO
  refine ⟨fun i => MemLp.ae_eq (heq.symm.mono fun k hk => congrFun hk i) (hO.1 i), ?_⟩
  filter_upwards [hO.2, heq] with k hk he i j
  rw [he]
  exact hk i j

theorem hardShiftMarked_cartesian_diag_le (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {u : Sector 2} (hu : SymmetricSector (cartesian c u)) :
    let f := cartesian c (marked (hardShiftData c hB hsmall) u)
    let w := cartesian c u
    (sectorInner f f).re ≤ hardShiftCartesianPrice c c.mass * (sectorInner w w).re := by
  obtain ⟨v, huv, hv, hs, hfin, hV⟩ := exists_hardShift_measurable_representative c hu
  have hc : 0 < c.mass := lt_of_lt_of_le hB (by linarith)
  have hC := hardShift_cartesian_congr c huv
  have heq := hardShift_cartesian_congr c
    (marked_congr (hardShiftData c hB hsmall) ((hardShift_sectorAC 2).ae_le huv))
  dsimp only
  rw [Boson.sectorInner_congr heq heq, Boson.sectorInner_congr hC hC]
  simpa only [hardShiftFreeMarked_zero_at_massCap c hB hsmall] using
    hardShiftFreeMarked_cartesian_diag_le c hB hsmall hc le_rfl hv hs hfin hV.1 0

end QG.Scalar.Scattering
