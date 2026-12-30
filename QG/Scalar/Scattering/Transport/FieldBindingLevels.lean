import QG.Scalar.Scattering.Transport.FieldCutLevels
import QG.Scalar.Scattering.Transport.FieldBindingCopies
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalChains

/-! The first successor levels and all assigned levels have cut actions. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges

namespace QG.Scalar.Scattering

open QG.Scalar.Binding

open private BindingPhysicalLevels.level_range from QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalLevels

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- A countable orthogonal family of tested levels on apart vacancies gives
a cut action for the projection onto their closed sum. -/
theorem FieldCutAction.of_vacancyLevels {ι : Type} [Countable ι]
    (P : ι → Op x.H) (hP : ∀ i, Body.project (P i)) (ha : Pairwise fun i l => P i * P l = 0)
    {I : ι → Set ℝ} (V : ∀ i, Vacancy x (I i)) (hV : Pairwise fun i l => (V i).apart (V l))
    (hr : ∀ i v, (V i).reads (P i v)) (h : ∀ i, FieldCutAction x (P i)) :
    FieldCutAction x (fieldCutLevelSum P) := by
  intro v hv
  exact FieldCutSequence.of_vacancies V hV (fun j => fieldCutLevelSum_hasSum P hP ha (v j))
    (fieldCut_bound_op (fieldCutLevelSum P) hv) (fun i j => hr i (v j)) (fun i => h i v hv)

/-- If the range of an operator consists of tested isometric images, that
operator has the cut action. -/
theorem FieldCutAction.of_isometry {K : Type*} [SeminormedAddCommGroup K] [NormedSpace ℂ K]
    (P : Op x.H) (e : K →ₗᵢ[ℂ] x.H.E) (hRange : range P ⊆ range e)
    (h : ∀ w : ℕ → K, (∃ C : ℝ, ∀ j, ‖w j‖ ≤ C) → FieldCutSequence x (fun j => e (w j))) :
    FieldCutAction x P := by
  intro v hv
  choose w hw using fun j => hRange (mem_range_self (v j))
  have hb : ∃ C : ℝ, ∀ j, ‖w j‖ ≤ C := by
    obtain ⟨C, hC⟩ := fieldCut_bound_op P hv
    refine ⟨C, fun j => ?_⟩
    calc
      ‖w j‖ = ‖e (w j)‖ := (e.norm_map (w j)).symm
      _ = ‖P (v j)‖ := congrArg norm (hw j)
      _ ≤ C := hC j
  rw [← funext hw]
  exact h w hb

variable {b : Radius} {p : Body.Calibration b} {j : ℕ}
  (G : FixedCompression.Inputs p x j) (S : BindingPhysicalSource.MovingSymmetries G)
  (h : BindingFirstCopies.HeadVacancyOrthogonal G)

/-- The closed sum of the actual first successor levels has the cut action. -/
theorem FieldCutAction.of_firstLevels :
    let A := BindingPhysicalChains.inputs G S h
    FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => A.first.level (a.1 + 1) a.2)) := by
  let D := BindingPhysicalChains.data G S h
  let A := BindingPhysicalChains.inputs G S h
  let P (a : ℕ × ℕ) := A.first.level (a.1 + 1) a.2
  change FieldCutAction x (fieldCutLevelSum P)
  let V (a : ℕ × ℕ) := BindingVacancyBanks.firstVacancy x a.2 a.1
  have hInjective : Function.Injective (fun a : ℕ × ℕ => (a.1 + 1, a.2)) := by
    rintro ⟨d, m⟩ ⟨e, n⟩ he
    change (d + 1, m) = (e + 1, n) at he
    obtain ⟨hde, hmn⟩ := Prod.mk.inj he
    exact Prod.ext (Nat.add_right_cancel hde) hmn
  have hRange (a : ℕ × ℕ) : range (P a) = range (BindingFirstCopies.firstNext G S a.1 a.2) := by
    change range ((BindingPhysicalLevels.firstLevels D).level (a.1 + 1) a.2) =
      range (BindingPhysicalLevels.firstEmbed D (a.1 + 1) a.2)
    exact BindingPhysicalLevels.level_range (BindingPhysicalLevels.firstEmbed D)
      D.firstOrthogonal (a.1 + 1) a.2
  have hP (a : ℕ × ℕ) : Body.project (P a) := A.first.projection (a.1 + 1) a.2
  have ha : Pairwise fun i l => P i * P l = 0 := by
    intro i l hil
    exact @ShiftLevels.apart _ _ A.first (i.1 + 1, i.2) (l.1 + 1, l.2)
      (fun he => hil (hInjective he))
  have hV : Pairwise fun i l => (V i).apart (V l) := by
    intro i l hil
    exact @BindingVacancyBanks.firstApart c x (i.2, i.1) (l.2, l.1)
      (fun he => hil ((Equiv.prodComm ℕ ℕ).injective he))
  refine FieldCutAction.of_vacancyLevels (x := x)
    (I := fun a : ℕ × ℕ => stripWindow (BindingHeadSupport.firstStrip a.2)) P hP ha V hV ?_ ?_
  · intro a v
    obtain ⟨w, hw⟩ := (hRange a).subset (mem_range_self v)
    rw [← hw]
    exact BindingFirstCopies.next_reads G S a.2 a.1 w
  · intro a
    exact FieldCutAction.of_isometry (x := x) (P a) (BindingFirstCopies.firstNext G S a.1 a.2)
      (hRange a).subset (FieldCutSequence.of_firstNext G S a.1 a.2)

/-- The closed sum of the actual assigned levels, including their heads,
has the cut action. -/
theorem FieldCutAction.of_assignedLevels :
    let A := BindingPhysicalChains.inputs G S h
    FieldCutAction x (fieldCutLevelSum (fun a : ℕ × (ℕ × ℕ) => A.assigned.level a.1 a.2)) := by
  let D := BindingPhysicalChains.data G S h
  let A := BindingPhysicalChains.inputs G S h
  let P (a : ℕ × (ℕ × ℕ)) := A.assigned.level a.1 a.2
  change FieldCutAction x (fieldCutLevelSum P)
  let V (a : ℕ × (ℕ × ℕ)) := BindingVacancyBanks.assignedVacancy x a.2.2 a.2.1 a.1
  have hInjective : Function.Injective (fun a : ℕ × (ℕ × ℕ) => (a.2.2, a.2.1, a.1)) := by
    rintro ⟨d, m, i⟩ ⟨e, n, l⟩ he
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨he.2.2, he.2.1, he.1⟩
  have hRange (a : ℕ × (ℕ × ℕ)) : range (P a) = range (BindingAssignedCopies.embed G S a.1 a.2) := by
    change range ((BindingPhysicalLevels.assignedLevels D).level a.1 a.2) =
      range (BindingPhysicalLevels.assignedEmbed D a.1 a.2)
    exact BindingPhysicalLevels.level_range (BindingPhysicalLevels.assignedEmbed D)
      D.assignedOrthogonal a.1 a.2
  have hP (a : ℕ × (ℕ × ℕ)) : Body.project (P a) := A.assigned.projection a.1 a.2
  have ha : Pairwise fun i l => P i * P l = 0 := A.assigned.apart
  have hV : Pairwise fun i l => (V i).apart (V l) := by
    intro i l hil
    exact @BindingVacancyBanks.assignedApart c x (i.2.2, i.2.1, i.1) (l.2.2, l.2.1, l.1)
      (fun he => hil (hInjective he))
  refine FieldCutAction.of_vacancyLevels (x := x)
    (I := fun a : ℕ × (ℕ × ℕ) => stripWindow a.2.2) P hP ha V hV ?_ ?_
  · intro a v
    obtain ⟨w, hw⟩ := (hRange a).subset (mem_range_self v)
    rw [← hw]
    exact BindingAssignedCopies.reads G S a.2.1 a.2.2 a.1 w
  · intro a
    exact FieldCutAction.of_isometry (x := x) (P a) (BindingAssignedCopies.embed G S a.1 a.2)
      (hRange a).subset (FieldCutSequence.of_assignedEmbed G S a.1 a.2)

end QG.Scalar.Scattering
