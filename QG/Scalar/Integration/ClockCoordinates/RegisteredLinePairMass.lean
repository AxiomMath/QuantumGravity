import QG.Scalar.Integration.Placement.RegisteredClockBlocks
import Mathlib.MeasureTheory.Integral.Prod

/-! Age sections and square integrability of the joined line read. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson
open Canonical.ReleasedColumn (ReleaseIndex)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Move age from the first coordinate to its position in the release law. -/
def lineAgeInsert : (ℝ × Front.Fine × Space3) ≃ᵐ ReleaseIndex :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Space3)).trans
      MeasurableEquiv.prodAssoc)

theorem lineAgeInsert_preserving (μ : Measure Front.Fine) [IsFiniteMeasure μ] :
    MeasurePreserving lineAgeInsert ((volume : Measure ℝ).prod (μ.prod (volume : Measure Space3)))
      (μ.prod (volume : Measure (ℝ × Space3))) :=
  (measurePreserving_prodAssoc μ (volume : Measure ℝ) (volume : Measure Space3)).comp
    (((Measure.measurePreserving_swap (μ := volume) (ν := μ)).prod
      (MeasurePreserving.id (volume : Measure Space3))).comp
      ((measurePreserving_prodAssoc volume μ (volume : Measure Space3)).symm MeasurableEquiv.prodAssoc))

/-- A read with constant mass on almost every age section is square
integrable after weighting by the scaled line coordinate. -/
theorem linePair_memLp (Z : RegisteredClockBlocks) (j : ℕ) (μ : Measure Front.Fine)
    [IsFiniteMeasure μ] (f : ReleaseIndex → completedHilbert.E)
    (hf : AEStronglyMeasurable f (μ.prod (volume : Measure (ℝ × Space3))))
    (C : ℝ)
    (hs : ∀ᵐ t : ℝ ∂volume,
      MemLp (fun q : Front.Fine × Space3 => f (q.1, t, q.2)) 2 (μ.prod volume) ∧
      (∫ q : Front.Fine × Space3, ‖f (q.1, t, q.2)‖ ^ 2 ∂μ.prod volume) = C)
    (a : Z.line.H.E) :
    MemLp (fun p : ReleaseIndex => Z.line.Y a (clockSpeed Z.s j * p.2.1) • f p) 2
      (μ.prod (volume : Measure (ℝ × Space3))) := by
  let ν := μ.prod (volume : Measure Space3)
  let m := (volume : Measure ℝ).prod ν
  let g (t : ℝ) := Z.line.Y a (clockSpeed Z.s j * t)
  have hSpeed : clockSpeed Z.s j ≠ 0 := by
    unfold clockSpeed gain r
    positivity
  have hg : MemLp g 2 volume := by
    refine MemLp.comp_of_map ?_ ((measurable_const.mul measurable_id).aemeasurable)
    rw [Real.map_volume_mul_left hSpeed]
    exact (Z.line.inner a a).1.smul_measure ENNReal.ofReal_ne_top
  let F (z : ℝ × Front.Fine × Space3) := g z.1 • f (lineAgeInsert z)
  have hFm : AEStronglyMeasurable F m :=
    hg.aestronglyMeasurable.comp_fst.smul
      (hf.comp_quasiMeasurePreserving (lineAgeInsert_preserving μ).quasiMeasurePreserving)
  have hI : Integrable (fun z => ‖F z‖ ^ 2) m := by
    refine (integrable_prod_iff (hFm.norm.pow 2)).mpr ⟨?_, ?_⟩
    · filter_upwards [hs] with t ht
      have hSlice := (memLp_two_iff_integrable_sq_norm ht.1.aestronglyMeasurable).mp ht.1
      change Integrable (fun q : Front.Fine × Space3 => ‖g t • f (q.1, t, q.2)‖ ^ 2) ν
      simpa only [norm_smul, mul_pow] using hSlice.const_mul (‖g t‖ ^ 2)
    · have hgSq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
      apply (hgSq.mul_const C).congr
      filter_upwards [hs] with t ht
      change ‖g t‖ ^ 2 * C =
        ∫ q : Front.Fine × Space3, ‖(‖g t • f (q.1, t, q.2)‖ ^ 2 : ℝ)‖ ∂ν
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      simp only [norm_smul, mul_pow]
      rw [integral_const_mul, ht.2]
  have hF : MemLp F 2 m := (memLp_two_iff_integrable_sq_norm hFm).mpr hI
  have hBack := hF.comp_measurePreserving ((lineAgeInsert_preserving μ).symm lineAgeInsert)
  refine (memLp_congr_ae (ae_of_all _ fun p => ?_)).mp hBack
  change g (lineAgeInsert.symm p).1 • f (lineAgeInsert (lineAgeInsert.symm p)) = g p.2.1 • f p
  have ht : (lineAgeInsert.symm p).1 = p.2.1 := rfl
  rw [ht, lineAgeInsert.apply_symm_apply]

end QG.Scalar.Integration.RegisteredClockBlocks
