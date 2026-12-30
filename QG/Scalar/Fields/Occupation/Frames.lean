import QG.ScalarModel.BlackHoles.BandTriples
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! The rotation probability law used in the ordered three-leg average. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel
open ScalarModel.BH.Guard

private abbrev Rotation := Matrix.specialOrthogonalGroup Axis ℝ

private theorem frame_iff_mem (Q : Mat3) : frame Q ↔ Q ∈ Rotation :=
  (Matrix.mem_specialOrthogonalGroup_iff.trans
    (and_congr (Matrix.mem_orthogonalGroup_iff' Axis ℝ) Iff.rfl)).symm

private theorem isClosed_frames : IsClosed {Q : Mat3 | frame Q} := by
  exact (isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const).inter
    (isClosed_eq continuous_id.matrix_det continuous_const)

theorem measurableSet_frames : MeasurableSet {Q : Mat3 | frame Q} :=
  isClosed_frames.measurableSet

private theorem frame_entry (Q : Mat3) (hQ : frame Q) (i j : Axis) : Q i j ∈ Icc (-1 : ℝ) 1 := by
  have hcol : ∑ k, Q k j ^ 2 = 1 := by
    have he := congrArg (fun A : Mat3 => A j j) hQ.1
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using he
  have hi : Q i j ^ 2 ≤ ∑ k, Q k j ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (Q k j)) (Finset.mem_univ i)
  rw [hcol] at hi
  exact ⟨by nlinarith, by nlinarith⟩

private theorem isCompact_frames : IsCompact {Q : Mat3 | frame Q} := by
  let B : Set Mat3 := univ.pi (fun _ => univ.pi fun _ => Icc (-1 : ℝ) 1)
  have hB : IsCompact B := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_Icc
  apply hB.of_isClosed_subset isClosed_frames
  intro Q hQ
  exact mem_univ_pi.mpr fun i => mem_univ_pi.mpr fun j => frame_entry Q hQ i j

private instance : CompactSpace Rotation := by
  apply isCompact_iff_compactSpace.mp
  convert isCompact_frames using 1
  ext Q
  exact (frame_iff_mem Q).symm

private instance : IsTopologicalGroup Rotation where
  continuous_mul := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun p : Rotation × Rotation => (p.1 : Mat3) * (p.2 : Mat3))
    exact (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun Q : Rotation => (Q : Mat3).transpose)
    exact continuous_subtype_val.matrix_transpose

private def rotationCompact : TopologicalSpace.PositiveCompacts Rotation where
  carrier := univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

private def rotationHaar : Measure Rotation := haarMeasure rotationCompact

private instance : IsProbabilityMeasure rotationHaar :=
  ⟨haarMeasure_self (K₀ := rotationCompact)⟩

/-- Haar probability on the rotation group, viewed as a measure on all matrices. -/
def frameMeasure : Measure Mat3 := rotationHaar.map Subtype.val

private theorem measurable_frame_coe : Measurable (Subtype.val : Rotation → Mat3) :=
  measurable_subtype_coe

theorem frameMeasure_frames : frames frameMeasure := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure (rotationHaar.map Subtype.val)), ?_, ?_⟩
  · exact (ae_map_iff measurable_frame_coe.aemeasurable measurableSet_frames).mpr
      (Eventually.of_forall fun Q : Rotation => (frame_iff_mem Q.val).mpr Q.property)
  · intro Q hQ
    let U : Rotation := ⟨Q, (frame_iff_mem Q).mp hQ⟩
    have hleft : Measurable (fun A : Mat3 => Q * A) :=
      (continuous_const.mul continuous_id).measurable
    have hU : Measurable (fun A : Rotation => U * A) :=
      (continuous_const.mul continuous_id).measurable
    have hmap : rotationHaar.map (fun A : Rotation => U * A) = rotationHaar :=
      map_mul_left_eq_self (haarMeasure rotationCompact) U
    rw [frameMeasure, Measure.map_map hleft measurable_frame_coe,
      show (fun A : Mat3 => Q * A) ∘ Subtype.val =
        Subtype.val ∘ (fun A : Rotation => U * A) from rfl,
      ← Measure.map_map measurable_frame_coe hU, hmap]

theorem frames_exists : ∃ μ, frames μ :=
  ⟨frameMeasure, frameMeasure_frames⟩

theorem frame_integral_mul_left {μ : Measure Mat3} (hμ : frames μ)
    {Q : Mat3} (hQ : frame Q) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Mat3 → E} (hf : AEStronglyMeasurable f μ) :
    (∫ A, f (Q * A) ∂μ) = ∫ A, f A ∂μ := by
  have hmap := hμ.2.2 Q hQ
  have hleft : Measurable (fun A : Mat3 => Q * A) :=
    (continuous_const.mul continuous_id).measurable
  have hmeas : AEStronglyMeasurable f (μ.map fun A => Q * A) := hmap.symm ▸ hf
  rw [← integral_map hleft.aemeasurable hmeas, hmap]

end QG.Scalar.Fields
