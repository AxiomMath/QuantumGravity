import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyBanks
import Mathlib.Analysis.InnerProductSpace.NormDet

/-! The fixed retained shape set for the original binding and moving copies. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel
open QG.Scalar.Binding (VacancyOrbitFamily VacancyRotation vacancyAct)
open QG.Scalar.Binding.BindingVacancyBanks (assignedLabel emissionLabel firstLabel
  assignedLabel_ne_movingLabel firstLabel_ne_assignedLabel firstLabel_ne_emissionLabel
  firstLabel_ne_movingLabel movingLabel_ne_emissionLabel)
open QG.Scalar.Binding.MovingVacancyBanks (label)
open private slot from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyBanks
open private patchShapes_measurable from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks

set_option autoImplicit false

/-- The first-chain, old-copy and moving-defect labels use the retained side. -/
def retainedLabel (i : ℕ) : Prop :=
  (∃ a, i = firstLabel a) ∨
  (∃ j d k, i = label (.oldCopy j d, k)) ∨
  ∃ j k, i = label (.defect j, k)

theorem not_retainedLabel_assigned (a : (ℕ × ℕ × ℕ) × ℕ) :
    ¬ retainedLabel (assignedLabel a) := by
  rintro (⟨b, h⟩ | ⟨j, d, k, h⟩ | ⟨j, k, h⟩)
  · exact firstLabel_ne_assignedLabel b a h.symm
  · exact assignedLabel_ne_movingLabel a (slot (.oldCopy j d, k)) h
  · exact assignedLabel_ne_movingLabel a (slot (.defect j, k)) h

theorem not_retainedLabel_late (j d k : ℕ) :
    ¬ retainedLabel (label (.lateCopy j d, k)) := by
  rintro (⟨a, h⟩ | ⟨j', d', k', h⟩ | ⟨j', k', h⟩)
  · exact firstLabel_ne_movingLabel a (slot (.lateCopy j d, k)) h.symm
  · cases congrArg Prod.fst (label.injective h)
  · cases congrArg Prod.fst (label.injective h)

theorem not_retainedLabel_emission (k : ℕ) : ¬ retainedLabel (emissionLabel k) := by
  rintro (⟨a, h⟩ | ⟨j, d, l, h⟩ | ⟨j, l, h⟩)
  · exact firstLabel_ne_emissionLabel a k h.symm
  · exact movingLabel_ne_emissionLabel (slot (.oldCopy j d, l)) k h.symm
  · exact movingLabel_ne_emissionLabel (slot (.defect j, l)) k h.symm

/-- Take both reflected shapes at each retained label in the same orbit family. -/
def retainedShapes {n : ℕ} (F : VacancyOrbitFamily n) : Set (Shell n) :=
  ⋃ i : {i : ℕ // retainedLabel i}, (F.patch i.val).shapes

theorem retainedShapes_measurable {n : ℕ} (F : VacancyOrbitFamily n) :
    MeasurableSet (retainedShapes F) :=
  MeasurableSet.iUnion fun i => patchShapes_measurable (F.patch i.val)

/-- On any recorded patch, membership in the retained union is exactly
retention of that patch's label. -/
theorem mem_retainedShapes_iff {n : ℕ} (F : VacancyOrbitFamily n)
    {i : ℕ} {y : Shell n} (hy : y ∈ (F.patch i).shapes) :
    y ∈ retainedShapes F ↔ retainedLabel i := by
  constructor
  · intro hs
    obtain ⟨j, hj⟩ := mem_iUnion.mp hs
    have e : j.val = i := by
      by_contra h
      exact (Set.disjoint_left.mp (F.apart h)) hj hy
    exact e ▸ j.property
  · exact fun hi => mem_iUnion.mpr ⟨⟨i, hi⟩, hy⟩

/-- The retained union is invariant under every spatial linear isometry
and relabelling of the legs. Reflection exchanges the two paired sides. -/
theorem retainedShapes_isometry {n : ℕ} (F : VacancyOrbitFamily n)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (π : Equiv.Perm (Fin n)) (y : Shell n) :
    (fun i => R (y (π i))) ∈ retainedShapes F ↔ y ∈ retainedShapes F := by
  have rotate (U : VacancyRotation) :
      vacancyAct U π y ∈ retainedShapes F ↔ y ∈ retainedShapes F := by
    simp only [retainedShapes, mem_iUnion, F.shapes_invariant]
  have hDet : |LinearMap.det R.toLinearEquiv.toLinearMap| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact R.toLinearIsometry.normDet_eq_one
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hDet with hR | hR
  · exact rotate ⟨R, hR⟩
  · let T := R.trans (LinearIsometryEquiv.neg ℝ)
    have hMap : T.toLinearEquiv.toLinearMap = (-1 : ℝ) • R.toLinearEquiv.toLinearMap := by
      apply LinearMap.ext
      intro z
      change -R z = (-1 : ℝ) • R z
      simp
    have hT : LinearMap.det T.toLinearEquiv.toLinearMap = 1 := by
      rw [hMap, LinearMap.det_smul, show Module.finrank ℝ Space3 = 3 by simp [Space3], hR]
      norm_num
    let U : VacancyRotation := ⟨T, hT⟩
    have hAct : (fun i => R (y (π i))) = -vacancyAct U π y := by
      funext i
      exact (neg_neg (R (y (π i)))).symm
    have flip (z : Shell n) (hz : z ∈ retainedShapes F) : -z ∈ retainedShapes F := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rcases hi with hs | ⟨q, hq, rfl⟩
      · exact Or.inr ⟨z, hs, rfl⟩
      · exact Or.inl (by simpa only [neg_neg] using hq)
    have hNeg (z : Shell n) : -z ∈ retainedShapes F ↔ z ∈ retainedShapes F := by
      refine ⟨fun hz => ?_, flip z⟩
      simpa only [neg_neg] using flip (-z) hz
    rw [hAct, hNeg]
    exact rotate U

end QG.Scalar.Integration.RegisteredShift
