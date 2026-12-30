import QG.Scalar.Scattering.Transport.FieldVacancySum
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFirstCopies
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingAssignedCopies

/-! The physical binding copies satisfy the scalar cut tests on bounded sources. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Scattering

open QG.Scalar.Binding

open private BindingPhysicalInsert.coordinate from QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalInsert
open private BindingAssignedCopies.Active BindingAssignedCopies.row_admitted
  BindingAssignedCopies.refined_active BindingAssignedCopies.refined_inactive
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingAssignedCopies

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem fieldCutSequence_finsetSum {ι : Type*} (A : Finset ι) {u : ι → ℕ → x.H.E}
    (h : ∀ i ∈ A, FieldCutSequence x (u i)) :
    FieldCutSequence x (fun j => ∑ i ∈ A, u i j) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact FieldCutSequence.zero
  | insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i A)).add
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

/-- At any recoil radius the actual two-parity physical embedding tests every
norm-bounded sequence in its source. -/
theorem FieldCutSequence.of_physicalEmbedding {radius : ℝ}
    (P : BindingPhysicalInsert.PlansAtRadius radius)
    (Q : BindingPhysicalSource.SourceAtRadius (x := x) radius)
    (v : ℕ → Q.space) (hv : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C) :
    FieldCutSequence x (fun j => BindingPhysicalInsert.embedding P Q (v j)) := by
  have hPart (even : Bool) : FieldCutSequence x (fun j =>
      (BindingPhysicalInsert.pieceInputs P Q even).embedding (BindingPhysicalInsert.coordinate Q even (v j))) := by
    let A := BindingPhysicalInsert.pieceInputs P Q even
    have hBound : ∃ C : ℝ, ∀ j, ‖BindingPhysicalInsert.coordinate Q even (v j)‖ ≤ C :=
      fieldCut_bound_op (x := x) (RowSign.parity x.θ.boundary.symmetry even) hv
    exact FieldCutSequence.of_vacancyInsert (P.plan even) x A.sourceMate A.coefficients
      (fun j => BindingPhysicalInsert.coordinate Q even (v j)) hBound
  simp only [BindingPhysicalInsert.embedding_apply]
  exact (hPart false).add (hPart true)

variable {b : Radius} {p : Body.Calibration b} {j : ℕ}
  (G : FixedCompression.Inputs p x j) (S : BindingPhysicalSource.MovingSymmetries G)

/-- The actual first successor satisfies the tests, including the zero source
below the assignment floor. -/
theorem FieldCutSequence.of_firstNext (d m : ℕ)
    (v : ℕ → (BindingPhysicalLevels.firstSource G m).E) (hv : ∃ C : ℝ, ∀ n, ‖v n‖ ≤ C) :
    FieldCutSequence x (fun n => BindingFirstCopies.firstNext G S d m (v n)) := by
  by_cases hm : GlobalTableSpectrum.floor j ≤ m
  · rw [BindingFirstCopies.firstNext_admitted G S d hm]
    have hm' := (le_max_left 1024 j).trans hm
    exact FieldCutSequence.of_physicalEmbedding (BindingVacancyCopies.firstPlans m d hm')
      (BindingPhysicalSource.first G S m hm') v hv
  · simp only [BindingFirstCopies.firstNext_beforeFloor G S d (lt_of_not_ge hm)]
    exact FieldCutSequence.zero

private theorem fieldCutSequence_of_refined (d : ℕ) (a : BindingHeadBins.Index)
    (v : ℕ → BindingHeadBins.component G a) (hv : ∃ C : ℝ, ∀ n, ‖v n‖ ≤ C) :
    FieldCutSequence x (fun n => BindingAssignedCopies.refined G S d a (v n)) := by
  by_cases ha : BindingAssignedCopies.Active (j := j) a
  · rw [BindingAssignedCopies.refined_active G S d a ha]
    have hm := BindingAssignedCopies.row_admitted ha
    exact FieldCutSequence.of_physicalEmbedding (BindingVacancyCopies.assignedPlans a d hm ha.2)
      (BindingPhysicalSource.assigned G S a hm) v hv
  · simp only [BindingAssignedCopies.refined_inactive G S d a ha]
    exact FieldCutSequence.zero

/-- Each whole-strip assigned copy, at the head or any successor depth,
inherits the tests from its finitely many refined physical bins. -/
theorem FieldCutSequence.of_assignedEmbed (d : ℕ) (a : ℕ × ℕ)
    (v : ℕ → (BindingPhysicalLevels.assignedSource G a).E) (hv : ∃ C : ℝ, ∀ n, ‖v n‖ ≤ C) :
    FieldCutSequence x (fun n => BindingAssignedCopies.embed G S d a (v n)) := by
  let w (k : Fin (BindingMesh.count a.2)) (n : ℕ) := BindingStripCopies.binVector G a.1 a.2 k (v n).val
  have hBin (k : Fin (BindingMesh.count a.2)) :
      FieldCutSequence x (fun n => BindingAssignedCopies.refined G S d (a.1, ⟨a.2, k⟩) (w k n)) := by
    have hBound : ∃ C : ℝ, ∀ n, ‖w k n‖ ≤ C :=
      fieldCut_bound_op (x := x) (BindingHeadBins.projection G (a.1, ⟨a.2, k⟩)) hv
    exact fieldCutSequence_of_refined G S d (a.1, ⟨a.2, k⟩) (w k) hBound
  have he : (fun n => BindingAssignedCopies.embed G S d a (v n)) =
      fun n => ∑ k, BindingAssignedCopies.refined G S d (a.1, ⟨a.2, k⟩) (w k n) := by
    funext n
    rw [BindingAssignedCopies.embed_apply]
    exact BindingStripCopies.assemble_apply G a.1 a.2 _ (v n)
  rw [he]
  exact fieldCutSequence_finsetSum Finset.univ (fun k _ => hBin k)

end QG.Scalar.Scattering
