import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseBody

/-! Countably many disjoint positive-mass lengths windows in each sorted cut. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]

private theorem exists_positive_split (μ : Measure X) [NullSingletonClass μ]
    {s : Set X} (hpos : 0 < μ s) :
    ∃ U, MeasurableSet U ∧ 0 < μ (s ∩ U) ∧ 0 < μ (s \ U) := by
  by_contra! h
  let ν := μ.restrict s
  have hν : ν ≠ 0 := by
    intro hz
    have hνs : ν univ = μ s := by simp [ν]
    simp only [hz, Measure.coe_zero, Pi.zero_apply] at hνs
    exact hpos.ne' hνs.symm
  have hsep (U : Set X) (hU : MeasurableSet U) : U ∈ ae ν ∨ Uᶜ ∈ ae ν := by
    by_cases hz : μ (s ∩ U) = 0
    · right
      rw [mem_ae_iff, compl_compl]
      simpa only [ν, Measure.restrict_apply hU, inter_comm] using hz
    · left
      rw [mem_ae_iff]
      change (μ.restrict s) Uᶜ = 0
      rw [Measure.restrict_apply hU.compl]
      have he : Uᶜ ∩ s = s \ U := by ext x; simp [and_comm]
      rw [he]
      exact nonpos_iff_eq_zero.mp (h U hU (pos_iff_ne_zero.mpr hz))
  obtain ⟨t, ht, hmem⟩ :=
    Filter.exists_subsingleton_mem_of_forall_separating (l := ae ν) MeasurableSet hsep
  have ht0 : ν t = 0 := by
    rcases ht.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
    · exact measure_empty
    · exact measure_singleton x
  have hnot : tᶜ ∈ ae ν := by rwa [mem_ae_iff, compl_compl]
  exact hν (ae_eq_bot.mp (empty_mem_iff_bot.mp ((inter_compl_self t) ▸ inter_mem hmem hnot)))

/-- A positive diffuse measure on a countably separated measurable space
supplies countably many pairwise disjoint measurable sets of positive mass. -/
theorem exists_disjoint_positive_windows (μ : Measure X) [NullSingletonClass μ]
    (hμ : 0 < μ univ) :
    ∃ s : ℕ → Set X, (∀ n, MeasurableSet (s n)) ∧ (∀ n, 0 < μ (s n)) ∧
      Pairwise (Disjoint on s) := by
  classical
  let S := {s : Set X // MeasurableSet s ∧ 0 < μ s}
  let split (s : S) : Set X := (exists_positive_split μ s.property.2).choose
  have hsplit (s : S) : MeasurableSet (split s) ∧ 0 < μ (s.val ∩ split s) ∧
      0 < μ (s.val \ split s) :=
    (exists_positive_split μ s.property.2).choose_spec
  let next (s : S) : S := ⟨s.val \ split s, s.property.1.diff (hsplit s).1, (hsplit s).2.2⟩
  let available : ℕ → S := fun n => next^[n] ⟨univ, MeasurableSet.univ, hμ⟩
  have havail (n : ℕ) : available (n + 1) = next (available n) :=
    iterate_succ_apply' next n _
  have hanti : Antitone (fun n => (available n).val) :=
    antitone_nat_of_succ_le (fun n => by rw [havail]; exact sdiff_subset)
  let s (n : ℕ) : Set X := (available n).val ∩ split (available n)
  refine ⟨s, fun n => (available n).property.1.inter (hsplit (available n)).1,
    fun n => (hsplit (available n)).2.1, ?_⟩
  have h (m n : ℕ) (hmn : m < n) : Disjoint (s m) (s n) := by
    have hn : s n ⊆ (available (m + 1)).val :=
      (inter_subset_left : s n ⊆ (available n).val).trans (hanti hmn)
    rw [havail] at hn
    apply disjoint_left.mpr
    intro x hx hxn
    exact (hn hxn).2 hx.2
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact h m n hlt
  · exact (h n m hgt).symm

/-- Both sorted physical cuts supply infinitely many distinct positive-mass
length windows. The norm later uses the sixfold pushforward of this law. -/
theorem exists_sortedTripleLength_windows (b : Bool) :
    ∃ s : ℕ → Set (sortedTriplePieceLengths b), (∀ n, MeasurableSet (s n)) ∧
      (∀ n, 0 < sortedTriplePieceLengthMeasure b (s n)) ∧ Pairwise (Disjoint on s) := by
  let _ := sortedTriplePieceLengthMeasure_nullSingleton b
  apply exists_disjoint_positive_windows
  rw [sortedTriplePieceLengthMeasure_univ]
  exact sortedTriplePiece_pos b

end QG.Scalar.Scattering.AnnularFrame
