import QG.Scalar.Measurements.Laboratory.CellSources
import QG.Scalar.Measurements.Laboratory.ExchangeSymmetry

/-! The simultaneous exchange of the compressed spectral sources with
their scalar copies, by reflection across the perpendicular to all
matched differences. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan

open ScalarModel Boson Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding.BindingPhysicalInsert (embedding)
open QG.Scalar.Binding.MovingCompatibility (inner_eq_zero_of_noScalarVacancy)
open QG.Scalar.Binding.VacancyPatchBanks (inner_eq_zero_of_apart)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)
    {M : UpperMesh} (G : ∀ j, Y.start ≤ j → Bins M j)

def motion : Unitary (base c).H (base c).H :=
  exchange (differences (Y.target G) (Y.source G))

theorem motion_involutive : Function.Involutive (Y.motion G) :=
  exchange_involutive _

theorem motion_source (a : Y.Slot G) (v : (Y.source G a).space) :
    Y.motion G v.val = embedding (Y.target G a) (Y.source G a) v := by
  refine exchange_pair _ ⟨a,v,rfl⟩ ?_
  rintro _ ⟨b,w,rfl⟩
  have h₁ := inner_eq_zero_of_noScalarVacancy _ (Y.target_reads G b w) (Y.source_clean G a v)
  have h₂ := inner_eq_zero_symm.mp
    (inner_eq_zero_of_noScalarVacancy _ (Y.target_reads G a v) (Y.source_clean G b w))
  rw [inner_sub_left, inner_add_right, inner_add_right, h₁, h₂, add_zero, zero_add, sub_eq_zero]
  by_cases h : b = a
  · subst b
    exact ((embedding (Y.target G a) (Y.source G a)).inner_map_map w v).symm
  · have hSlots : b.val ≠ a.val := fun he => h (Subtype.ext he)
    exact (Y.source_disjoint G h w v).trans
      (inner_eq_zero_of_apart (base c) _ _ (Patches.patch_apart (base c) M hSlots)
        (Y.target_reads G b w) (Y.target_reads G a v)).symm

/-- Identity on the orthogonal complement of all the source and image
subspaces. The two kernel tests cover every bin at every dyad. -/
theorem motion_fixes (v : completedHilbert.E) (hs : ∀ j, Y.cut j v = 0)
    (ht : ∀ j, Y.cut j (Y.motion G v) = 0) : Y.motion G v = v := by
  apply exchange_fixes
  rintro _ ⟨a,w,rfl⟩
  have hSource (z : completedHilbert.E) (hz : ∀ j, Y.cut j z = 0) :
      ⟪w.val, z⟫_ℂ = 0 := by
    obtain ⟨y,hy⟩ := Y.source_below G a w.property
    have e : ⟪Y.cut a.val.1 y, z⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, (Y.project _).1.adjoint_eq,
        hz, inner_zero_right]
    exact (congrArg (fun u : completedHilbert.E => ⟪u, z⟫_ℂ) hy).symm.trans e
  have hTarget : ⟪Y.motion G w.val, v⟫_ℂ = 0 := by
    have h := (Y.motion G).inner_map_map w.val (Y.motion G v)
    erw [Y.motion_involutive G v] at h
    exact h.trans (hSource _ ht)
  erw [inner_sub_left, ← Y.motion_source G a w, hTarget, sub_zero]
  exact hSource _ hs

/-- A vacant column supported on shapes apart from the laboratory
patches is untouched, for all energies. -/
theorem motion_vacancy {I : Set ℝ} (V : Canonical.BindingRanges.Vacancy (base c) I)
    (hV : ∀ a : Y.Slot G, (Patches.patch (base c) M a.val).apart V)
    {v : (base c).H.E} (hv : V.reads v) : Y.motion G v = v := by
  apply exchange_fixes
  rintro _ ⟨a,w,rfl⟩
  rw [inner_sub_left, inner_eq_zero_symm.mp
    (inner_eq_zero_of_noScalarVacancy V hv (Y.source_clean G a w)),
    inner_eq_zero_of_apart (base c) _ V (hV a) (Y.target_reads G a w) hv, sub_zero]

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
