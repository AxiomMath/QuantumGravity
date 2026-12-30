import QG.Scalar.Fields.Occupation.Frames
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFockMate

/-! Right invariance of an arbitrary frame law in the canonical triple selector. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open QG.Scalar.Binding (VacancySO3 vacancySO3Haar)
open Fields (measurableSet_frames)
open private frame_iff_mem from QG.Scalar.Fields.Occupation.Frames
open private vacancySO3_univ from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
open private vacancyFrameHaar_right_preserving from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFockMate

set_option autoImplicit false

private theorem frameLaw_eq_haar {μ : Measure Mat3} (hμ : Guard.frames μ) :
    μ = Measure.map (Subtype.val : VacancySO3 → Mat3) vacancySO3Haar := by
  let f : VacancySO3 → Mat3 := Subtype.val
  let ν := μ.comap f
  have hSet : (VacancySO3 : Set Mat3) = {Q : Mat3 | Guard.frame Q} :=
    Set.ext fun Q => (frame_iff_mem Q).symm
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe (hSet ▸ measurableSet_frames)
  let : IsProbabilityMeasure μ := hμ.1
  have hMap : Measure.map f ν = μ := by
    rw [hf.map_comap, Measure.restrict_eq_self_of_ae_mem]
    filter_upwards [hμ.2.1] with Q hQ
    exact ⟨⟨Q, (frame_iff_mem Q).mp hQ⟩, rfl⟩
  have hUniv : ν univ = 1 := by
    rw [← show Measure.map f ν univ = ν univ by simp [Measure.map_apply hf.measurable],
      hMap, measure_univ]
  let : IsProbabilityMeasure ν := ⟨hUniv⟩
  let : Measure.IsMulLeftInvariant ν := by
    constructor
    intro g
    apply hf.map_injective
    rw [Measure.map_map hf.measurable (measurable_const_mul g)]
    change Measure.map ((g.val * ·) ∘ f) ν = _
    rw [← Measure.map_map (measurable_const_mul g.val) hf.measurable, hMap]
    exact hμ.2.2 g.val ((frame_iff_mem g.val).mpr g.property)
  have hHaar := Measure.haarMeasure_unique ν vacancySO3_univ
  change ν = ν univ • vacancySO3Haar at hHaar
  rw [hUniv, one_smul] at hHaar
  rw [← hHaar, hMap]

/-- Right multiplication acts on the entire matrix space by a measurable equivalence. -/
def lineFrameRight (g : VacancySO3) : Mat3 ≃ᵐ Mat3 where
  toFun A := A * g.val
  invFun A := A * g⁻¹.val
  left_inv A := by
    change A * g.val * (g⁻¹ : VacancySO3).val = A
    rw [mul_assoc]
    change A * (g * g⁻¹).val = A
    rw [mul_inv_cancel, show (1 : VacancySO3).val = (1 : Mat3) from rfl, mul_one]
  right_inv A := by
    change A * (g⁻¹ : VacancySO3).val * g.val = A
    rw [mul_assoc]
    change A * (g⁻¹ * g).val = A
    rw [inv_mul_cancel, show (1 : VacancySO3).val = (1 : Mat3) from rfl, mul_one]
  measurable_toFun := (continuous_id.mul continuous_const).measurable
  measurable_invFun := (continuous_id.mul continuous_const).measurable

/-- Every frame probability satisfying the canonical left-invariance law is
also preserved by right multiplication with any proper frame. -/
theorem lineFrameRight_preserving {μ : Measure Mat3} (hμ : Guard.frames μ) (g : VacancySO3) :
    MeasurePreserving (lineFrameRight g) μ μ := by
  refine ⟨(lineFrameRight g).measurable, ?_⟩
  let f : VacancySO3 → Mat3 := Subtype.val
  have hf : Measurable f := measurable_subtype_coe
  rw [frameLaw_eq_haar hμ, Measure.map_map (lineFrameRight g).measurable hf]
  change Measure.map (f ∘ (· * g)) vacancySO3Haar = _
  rw [← Measure.map_map hf (measurable_mul_const g), (vacancyFrameHaar_right_preserving g).map_eq]

end QG.Scalar.Integration.RegisteredClockBlocks
