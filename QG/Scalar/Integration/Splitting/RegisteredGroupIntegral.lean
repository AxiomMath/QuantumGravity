import QG.Scalar.Integration.Splitting.RegisteredGroupCount
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Operator-valued Bochner integrals preserve the grouped action. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Scattering
open private groupFamilies_limit from QG.Scalar.Integration.Splitting.RegisteredGroupCount

set_option autoImplicit false

/-- Integrating a family of group actions preserves the action at the same time end. -/
theorem groupFamilies_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : Constants} {x : Realized c} {out : Bool} {f : α → Op x.H}
    (hf : Integrable f μ) (h : ∀ a, FieldAction out (groupFamilies x) (groupFamilies x) (f a)) :
    FieldAction out (groupFamilies x) (groupFamilies x) (∫ a, f a ∂μ) := by
  let P := groupFamilies x
  let A : Submodule ℂ (Op x.H) :=
    { carrier := {T | FieldAction out P P T}
      zero_mem' := fun _ _ => by
        simp only [zero_apply]
        exact (fieldClose out P).zero_mem
      add_mem' := fun hT hU => hT.add hU
      smul_mem' := fun z _ hT => hT.smul z }
  have hClosed : IsClosed (A : Set (Op x.H)) := by
    apply isClosed_of_closure_subset
    intro T hT
    obtain ⟨g, hg, hLim⟩ := mem_closure_iff_seq_limit.mp hT
    exact groupFamilies_limit hLim hg
  let : CompleteSpace A := hClosed.completeSpace_coe
  let F (a : α) : A := ⟨f a, h a⟩
  have hF : Integrable F μ := by
    refine ⟨?_, hf.hasFiniteIntegral⟩
    have hEmbed := (isometry_subtype_coe (s := (A : Set (Op x.H)))).isEmbedding
    exact hEmbed.aestronglyMeasurable_comp_iff.mp hf.aestronglyMeasurable
  have hIntegral : (∫ a, f a ∂μ) = A.subtypeL (∫ a, F a ∂μ) :=
    A.subtypeL.integral_comp_comm hF
  change (∫ a, f a ∂μ) ∈ A
  rw [hIntegral]
  exact (∫ a, F a ∂μ).property

end QG.Scalar.Integration.RegisteredSplitting
