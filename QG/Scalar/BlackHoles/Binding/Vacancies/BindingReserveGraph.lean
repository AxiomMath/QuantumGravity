import QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveInputs
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletionGraph

/-! Ordinary energy graph control of the selected physical binding before
the final cut and its true-energy comparison are supplied. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges

namespace QG.Scalar.Binding.BindingReserveGraph

open BindingChainAssembly PhysicalBindingShiftGraph
open GlobalTableSpectrum (floor)
open private rowSpan_fixes_energy le_half_scale from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private block_lower_ge from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadSupport
open private fixedProjection from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins
open private level_annihilates_lowNumber from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b} {j : ℕ}
  {G : FixedCompression.Inputs p x j} (A : Inputs G)

private theorem first_read (m d : ℕ) (v : x.H.E) :
    (BindingVacancyBanks.firstVacancy x m d).reads (A.first.level (d + 1) m v) := by
  obtain ⟨a, ha, hr⟩ := A.firstCopies m d _ ⟨v, rfl⟩
  exact BindingVacancyBanks.first_reads_hasSum x m d ha hr

private theorem assigned_read (m i d : ℕ) (v : x.H.E) :
    (BindingVacancyBanks.assignedVacancy x i m d).reads (A.assigned.level d (m, i) v) := by
  obtain ⟨a, ha, hr⟩ := A.assignedCopies m i d _ ⟨v, rfl⟩
  exact BindingVacancyBanks.assigned_reads_hasSum x i m d ha hr

theorem first_graph : TwoSidedOrdinaryGraph A.first.shift := by
  obtain ⟨lo, hi, hlo, hhi, hw⟩ := BindingHeadSupport.firstWeight
  have hfloor : 1 ≤ floor j := (by decide : 1 ≤ 1024).trans (le_max_left _ _)
  refine first_chain_graph_of_support (A.first.chain A.firstIntertwining) p (floor j)
    BindingHeadSupport.firstStrip ⟨lo, hi, hlo, hhi, fun m hm => hw m (hfloor.trans hm)⟩ ?_ ?_ ?_
  · intro m hm
    change A.first.level 0 m = 0
    rw [first_head A, BindingCopySupport.fixedRow_beforeFloor G hm]
  · intro m hm U hU hband v
    have hrow (copy : Bool) (u : x.H.E) :
        x.F.energy.P U (RowProjections.row x p (floor j) m copy u) =
          RowProjections.row x p (floor j) m copy u := by
      refine rowSpan_fixes_energy (p := p) (m := m) (copy := copy) hU ?_ ?_
      · intro n hard g k σ hn
        exact hband _ (G.enclosure m ((le_max_right 1024 j).trans hm) copy hard n univ g k σ hn)
      · rw [← RowProjections.rowRange x p (floor j) m hm copy]
        exact ⟨u, rfl⟩
    change x.F.energy.P U (A.first.level 0 m v) = A.first.level 0 m v
    rw [first_head A]
    change x.F.energy.P U (RowProjections.row x p (floor j) m false v +
      (RowProjections.row x p (floor j) m true v - RowProjections.row x p (floor j) m true (G.moving v))) = _
    rw [map_add, map_sub, hrow, hrow, hrow]
    rfl
  · intro m d v
    exact ⟨BindingVacancyBanks.firstVacancy x m d, first_read A m d v⟩

theorem assigned_graph : TwoSidedOrdinaryGraph A.assigned.shift := by
  apply assigned_chain_graph_of_support (A.assigned.chain A.assignedIntertwining)
  · intro m i hi
    have hstrip : stripProjection G m i = 0 := by
      by_cases hm : floor j ≤ m
      · apply BindingCopySupport.strip_eq_zero_of_disjoint G
        rw [Set.disjoint_left]
        intro d hd hw
        have hm' : 1024 ≤ m := (le_max_left 1024 j).trans hm
        have hdlo : (m : ℝ) ≤ d := ((le_half_scale hm').trans (block_lower_ge hm')).trans hw.1
        have hdi : (i : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hi
        exact (not_lt_of_ge (hdi.trans hdlo)) hd.2
      · exact BindingCopySupport.strip_beforeFloor G (lt_of_not_ge hm) i
    change A.assigned.level 0 (m, i) = 0
    rw [assigned_head A, hstrip, mul_zero, zero_mul]
  · intro m i d v
    exact ⟨BindingVacancyBanks.assignedVacancy x i m d, assigned_read A m i d v⟩

/-- The preselected binding and its inverse are already the identity on
the full ordinary zero-, one- and two-particle subspace. -/
theorem fixes_lowNumber (v : x.H.E) :
    unitary A (lowNumber x v) = lowNumber x v ∧ (unitary A).symm (lowNumber x v) = lowNumber x v := by
  let w := lowNumber x v
  have hFirst (d m : ℕ) : A.first.level d m w = 0 := by
    apply level_annihilates_lowNumber (A.first.projection d m) _ v
    intro u
    cases d with
    | zero =>
      rw [first_head A]
      by_cases hm : floor j ≤ m
      · have hrow (copy : Bool) (z : x.H.E) :
            lowNumber x (RowProjections.row x p (floor j) m copy z) = 0 := by
          apply rowSpan_lowNumber_zero (p := p) (m := m) (copy := copy) (U := univ)
          rw [← RowProjections.rowRange x p (floor j) m hm copy]
          exact ⟨z, rfl⟩
        change lowNumber x (RowProjections.row x p (floor j) m false u +
          (RowProjections.row x p (floor j) m true u -
            RowProjections.row x p (floor j) m true (G.moving u))) = 0
        simp only [map_add, map_sub, hrow, sub_zero, add_zero]
      · rw [BindingCopySupport.fixedRow_beforeFloor G (lt_of_not_ge hm), zero_apply, map_zero]
    | succ d => exact vacancy_lowNumber_zero _ (first_read A m d u)
  have hAssigned : ∀ d a, A.assigned.level d a w = 0 := by
    rintro d ⟨m, i⟩
    apply level_annihilates_lowNumber (A.assigned.projection d (m, i)) _ v
    intro u
    exact vacancy_lowNumber_zero _ (assigned_read A m i d u)
  have hfixed : G.fixed w = 0 := (first_head_sum A w).unique (hasSum_zero.congr_fun fun m => hFirst 0 m)
  have hhead : A.head w = 0 := norm_eq_zero.mp (by rw [A.headNorm, hfixed, norm_zero])
  have hunitary : unitary A w = w := by
    change A.head w + A.assigned.shift (A.first.shift.toContinuousLinearMap.adjoint w) = w
    rw [hhead, A.first.adjoint_identityOutside w hFirst, A.assigned.shift_identityOutside w hAssigned, zero_add]
  exact ⟨hunitary, (unitary A).symm_apply_eq.mpr hunitary.symm⟩

/-- Both directions of the ambient binding map have their ordinary graph
control independently of the final factor family. -/
theorem graph (support : BindingCompletionGraph.ExactBinSupport G A.head) :
    GraphControl x.F.energy (unitary A) ∧ GraphControl x.F.energy (unitary A).symm := by
  have hFixed := (BindingCompletion.head_laws G.fixed A.head (fixedProjection G) A.headNorm).1
  obtain ⟨hV, hVa⟩ := BindingCompletionGraph.head_graph G A.head hFixed support
  exact BindingCompletionGraph.completion_graph (completionData A) hV hVa
    (first_graph A) (assigned_graph A)

theorem physical_graph {C τ : ℝ} (D : BindingReserveInputs.Data x p j C τ) :
    GraphControl x.F.energy (D.binding D.physicalSymmetries) ∧
    GraphControl x.F.energy (D.binding D.physicalSymmetries).symm :=
  graph _ (BindingPhysicalChains.exactBinSupport D.fixed D.physicalSymmetries D.headApart)

end QG.Scalar.Binding.BindingReserveGraph
