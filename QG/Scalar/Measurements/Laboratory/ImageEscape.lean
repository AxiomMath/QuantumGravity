import QG.Scalar.Measurements.Laboratory.CellExchange
import QG.Scalar.Scattering.Transport.FieldBindingLevels

/-! The image of the assembled laboratory source satisfies the field cut tests. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan

open ScalarModel ScalarModel.BH Boson Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open Scattering (FieldCutAction FieldCutSequence fieldCutLevelSum fieldCutLevelSum_hasSum
  fieldCut_bound_op)
open QG.Scalar.Binding.BindingPhysicalInsert (embedding)

set_option autoImplicit false

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)
  {M : UpperMesh} (G : ∀ j, Y.start ≤ j → Bins M j)

def slotCut (a : Y.Slot G) : Op completedHilbert :=
  Y.part M a.val.1 a.property.choose a.val.2

theorem slot_project (a : Y.Slot G) : Body.project (Y.slotCut G a) := by
  have h := (Y.request a.val.1 a.property.choose).piece_projection
    (Y.cutStar a.val.1) M a.val.2
  exact ⟨h.isSelfAdjoint, h.isIdempotentElem⟩

theorem slot_pairwise : Pairwise (fun a b => Y.slotCut G a * Y.slotCut G b = 0) := by
  intro a b hab
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  change ⟪w, Y.slotCut G a (Y.slotCut G b v)⟫_ℂ = ⟪w, (0 : completedHilbert.E)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, (Y.slot_project G a).1.adjoint_eq, inner_zero_right]
  exact Y.source_disjoint G hab ⟨Y.slotCut G a w, ⟨w, rfl⟩⟩ ⟨Y.slotCut G b v, ⟨v, rfl⟩⟩

/-- Each column is tested on its own physical patch, and the orthogonal
projection sum assembles these tests on every bounded input sequence. -/
theorem image_escape :
    FieldCutAction (base c) (unitaryOp (Y.motion G) * fieldCutLevelSum (H := (base c).H) (Y.slotCut G)) := by
  intro v hv
  let w (a : Y.Slot G) (n : ℕ) : (Y.source G a).space :=
    ⟨Y.slotCut G a (v n), ⟨v n, rfl⟩⟩
  let u (a : Y.Slot G) (n : ℕ) := Y.motion G (Y.slotCut G a (v n))
  have hImage (a : Y.Slot G) (n : ℕ) : u a n = embedding (Y.target G a) (Y.source G a) (w a n) :=
    Y.motion_source G a (w a n)
  let V (a : Y.Slot G) := Patches.patch (base c) M a.val
  have hApart : Pairwise (fun a b : Y.Slot G => (V a).apart (V b)) :=
    fun _ _ hab => Patches.patch_apart (base c) M (fun he => hab (Subtype.ext he))
  refine FieldCutSequence.of_vacancies (u := u) V hApart ?_ (fieldCut_bound_op _ hv) ?_ ?_
  · intro n
    exact (fieldCutLevelSum_hasSum (Y.slotCut G) (Y.slot_project G) (Y.slot_pairwise G)
      (v n)).mapL (unitaryOp (Y.motion G))
  · intro a n
    rw [hImage]
    exact Y.target_reads G a (w a n)
  · intro a
    have hBound : ∃ C : ℝ, ∀ n, ‖w a n‖ ≤ C := by
      change ∃ C : ℝ, ∀ n, ‖Y.slotCut G a (v n)‖ ≤ C
      exact fieldCut_bound_op (x := base c) (Y.slotCut G a) hv
    rw [show u a = (fun n => embedding (Y.target G a) (Y.source G a) (w a n)) from
      funext (hImage a)]
    exact FieldCutSequence.of_physicalEmbedding (Y.target G a) (Y.source G a) (w a) hBound

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
