import QG.Scalar.Integration.Propagation.RegisteredShiftShapes
import QG.Scalar.Integration.Placement.RegisteredSparePatch
import QG.Scalar.Measurements.Laboratory.PatchAddresses

/-! Classification of the two hard sectors of a framed vacancy. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel Canonical.BindingRanges

set_option autoImplicit false

/-- Retention is read on the full support of each sign of each shape,
independently of the energy strip. -/
def OnSide {c : Constants} {x : Realized c} {I : Set ℝ} (V : Vacancy x I)
    (retained : Prop) : Prop :=
  (∀ y ∈ V.five.shapes, y ∈ retainedShapes QG.Scalar.Binding.vacancyFrameFive.toVacancyOrbitFamily ↔ retained) ∧
  (∀ y ∈ V.six.shapes, y ∈ retainedShapes QG.Scalar.Binding.vacancyFrameSix.toVacancyOrbitFamily ↔ retained)

open Set
open QG.Scalar.Binding (vacancyFrameFive vacancyFrameSix vacancyFramePatch)
open QG.Scalar.Binding.BindingVacancyBanks (assignedLabel assignedVacancy firstLabel firstVacancy)
open Canonical.RadialDelay (UpperMesh)
open private firstLevelStrip from QG.Scalar.BlackHoles.Binding.Vacancies.BindingVacancyBanks

private theorem onSide_shapeUnion {c : Constants} {x : Realized c} {I : Set ℝ}
    (V : Vacancy x I) {ι : Type*} (tag : ι → ℕ) {retained : Prop}
    (hTag : ∀ k, retainedLabel (tag k) ↔ retained)
    (hFive : V.five.shapes = ⋃ k, (vacancyFrameFive.patch (tag k)).shapes)
    (hSix : V.six.shapes = ⋃ k, (vacancyFrameSix.patch (tag k)).shapes) :
    OnSide V retained := by
  constructor
  · intro y hy
    rw [hFive] at hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    exact (mem_retainedShapes_iff vacancyFrameFive.toVacancyOrbitFamily hk).trans (hTag k)
  · intro y hy
    rw [hSix] at hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    exact (mem_retainedShapes_iff vacancyFrameSix.toVacancyOrbitFamily hk).trans (hTag k)

variable {c : Constants} (x : Realized c)

private theorem onSide_bank {α β : Type*} (strip : α → ℕ) (label : (α × β) ↪ ℕ)
    (a : α) {retained : Prop} (hTag : ∀ k, retainedLabel (label (a, k)) ↔ retained) :
    OnSide (QG.Scalar.Binding.VacancyPatchBanks.bank x strip label a) retained :=
  onSide_shapeUnion _ (fun k => label (a, k)) hTag
    (QG.Scalar.Binding.VacancyPatchBanks.five_shapes x strip label a)
    (QG.Scalar.Binding.VacancyPatchBanks.six_shapes x strip label a)

/-- First-chain vacancies belong to the retained side. -/
theorem onSide_firstVacancy (m j : ℕ) : OnSide (firstVacancy x m j) True :=
  onSide_bank x firstLevelStrip firstLabel (m, j) fun k =>
    iff_true_intro (Or.inl ⟨((m, j), k), rfl⟩)

private theorem onSide_movingBank (old late : ℕ → ℕ) (defect : ℕ → ℝ)
    (key : MovingPatch) {retained : Prop}
    (hTag : ∀ k, retainedLabel (QG.Scalar.Binding.MovingVacancyBanks.label (key, k)) ↔ retained) :
    OnSide (QG.Scalar.Binding.MovingVacancyBanks.bank x old late defect key) retained :=
  onSide_shapeUnion _ (fun k => QG.Scalar.Binding.MovingVacancyBanks.label (key, k)) hTag
    (QG.Scalar.Binding.MovingVacancyBanks.five_shapes x old late defect key)
    (QG.Scalar.Binding.MovingVacancyBanks.six_shapes x old late defect key)

/-- Old moving copies belong to the retained side. -/
theorem onSide_oldCopy (old late : ℕ → ℕ) (defect : ℕ → ℝ) (j d : ℕ) :
    OnSide (QG.Scalar.Binding.MovingVacancyBanks.bank x old late defect (.oldCopy j d)) True :=
  onSide_movingBank x old late defect (.oldCopy j d) fun k =>
    iff_true_intro (Or.inr (Or.inl ⟨j, d, k, rfl⟩))

/-- Moving defects belong to the retained side. -/
theorem onSide_defect (old late : ℕ → ℕ) (defect : ℕ → ℝ) (j : ℕ) :
    OnSide (QG.Scalar.Binding.MovingVacancyBanks.bank x old late defect (.defect j)) True :=
  onSide_movingBank x old late defect (.defect j) fun k =>
    iff_true_intro (Or.inr (Or.inr ⟨j, k, rfl⟩))

/-- Assigned binding vacancies lie outside the retained side. -/
theorem onSide_assignedVacancy (i m j : ℕ) : OnSide (assignedVacancy x i m j) False :=
  onSide_bank x Prod.fst assignedLabel (i, m, j) fun k =>
    iff_false_intro (not_retainedLabel_assigned ((i, m, j), k))

/-- Late moving copies lie outside the retained side. -/
theorem onSide_lateCopy (old late : ℕ → ℕ) (defect : ℕ → ℝ) (j d : ℕ) :
    OnSide (QG.Scalar.Binding.MovingVacancyBanks.bank x old late defect (.lateCopy j d)) False :=
  onSide_movingBank x old late defect (.lateCopy j d) fun k =>
    iff_false_intro (not_retainedLabel_late j d k)

/-- The spare patch uses an excluded emission-family label. -/
theorem onSide_sparePatch (I : Set ℝ) (a : ℕ × ℕ) :
    OnSide (vacancyFramePatch x I (spareLabel a)) False :=
  ⟨fun _ hy => (mem_retainedShapes_iff vacancyFrameFive.toVacancyOrbitFamily hy).trans
      (iff_false_intro (not_retainedLabel_emission _)),
    fun _ hy => (mem_retainedShapes_iff vacancyFrameSix.toVacancyOrbitFamily hy).trans
      (iff_false_intro (not_retainedLabel_emission _))⟩

/-- Every laboratory cell patch lies outside the retained side. -/
theorem onSide_laboratoryPatch (M : UpperMesh) (a : ℕ × ℕ) :
    OnSide (QG.Scalar.Measurements.Laboratory.Patches.patch x M a) False :=
  onSide_bank x (QG.Scalar.Measurements.Laboratory.Patches.strip M) QG.Scalar.Measurements.Laboratory.Patches.label a
    fun _ => iff_false_intro (not_retainedLabel_emission _)

/-- The whole emission bank lies outside the retained side. -/
theorem onSide_emissionPatch (i : QG.Scalar.Microscopic.EmissionBanks.Key) :
    OnSide (QG.Scalar.Microscopic.EmissionBanks.patch x i) False := by
  have hBank := onSide_bank x QG.Scalar.Microscopic.EmissionBanks.price QG.Scalar.Microscopic.EmissionBanks.label i
    (fun _ => iff_false_intro (not_retainedLabel_emission _))
  exact ⟨hBank.1, hBank.2⟩

/-- The marked emission depth inherits the side of the whole bank. -/
theorem onSide_emissionDepthPatch (i : QG.Scalar.Microscopic.EmissionBanks.Key) (d : ℕ) :
    OnSide (QG.Scalar.Microscopic.EmissionBanks.depthPatch x i d) False :=
  ⟨fun y hy => (onSide_emissionPatch x i).1 y ((QG.Scalar.Microscopic.EmissionBanks.depthWithin x i d).1 hy),
    fun y hy => (onSide_emissionPatch x i).2 y ((QG.Scalar.Microscopic.EmissionBanks.depthWithin x i d).2 hy)⟩

end QG.Scalar.Integration.RegisteredShift
