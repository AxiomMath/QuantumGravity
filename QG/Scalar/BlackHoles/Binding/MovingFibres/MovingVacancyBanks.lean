import QG.Scalar.BlackHoles.Binding.Vacancies.BindingVacancyBanks

/-! Countable framed vacancy banks for the actual old copies, late copies,
and closed defect windows of the moving assignment. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical

namespace QG.Scalar.Binding.MovingVacancyBanks

open BindingVacancyBanks (movingLabel emissionLabel firstVacancy assignedVacancy)
open private unionPatch unionPatch_shapes from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks

private def address : MovingPatch ↪ (ℕ × ℕ) where
  toFun
    | .oldCopy j d => (0, Nat.pair j d)
    | .lateCopy j d => (1, Nat.pair j d)
    | .defect j => (2, j)
  inj' a b h := by
    cases a <;> cases b <;> simp_all [Nat.pair_eq_pair]

private def keyCode : MovingPatch ↪ ℕ where
  toFun a := Nat.pair (address a).1 (address a).2
  inj' _ _ h := address.injective (Prod.ext (Nat.pair_eq_pair.mp h).1 (Nat.pair_eq_pair.mp h).2)

private def slot : (MovingPatch × ℕ) ↪ ℕ where
  toFun a := Nat.pair (keyCode a.1) a.2
  inj' _ _ h := Prod.ext (keyCode.injective (Nat.pair_eq_pair.mp h).1) (Nat.pair_eq_pair.mp h).2

/-- One framed label for each moving patch and internal multiplicity slot. -/
def label : (MovingPatch × ℕ) ↪ ℕ := slot.trans movingLabel

variable {c : Constants} (x : Realized c) (old late : ℕ → ℕ) (defect : ℕ → ℝ)

/-- The actual moving window is measurable, with both defect endpoints included. -/
theorem measurable_window (key : MovingPatch) : MeasurableSet (key.window old late defect) := by
  cases key with
  | oldCopy => exact measurableSet_Ico
  | lateCopy => exact measurableSet_Ico
  | defect => exact measurableSet_Icc

/-- A single framed patch inside the exact window of the chosen moving key. -/
def copy (key : MovingPatch) (k : ℕ) : Vacancy x (key.window old late defect) :=
  vacancyFramePatch x (key.window old late defect) (label (key, k))

/-- The union of the countably many framed patches for one moving key. -/
def bank (key : MovingPatch) : Vacancy x (key.window old late defect) :=
  ⟨unionPatch vacancyFrameFive.toVacancyOrbitFamily (fun k : ℕ => label (key, k)),
    unionPatch vacancyFrameSix.toVacancyOrbitFamily (fun k : ℕ => label (key, k))⟩

theorem five_shapes (key : MovingPatch) : (bank x old late defect key).five.shapes =
    ⋃ k : ℕ, (copy x old late defect key k).five.shapes :=
  unionPatch_shapes vacancyFrameFive.toVacancyOrbitFamily _

theorem six_shapes (key : MovingPatch) : (bank x old late defect key).six.shapes =
    ⋃ k : ℕ, (copy x old late defect key k).six.shapes :=
  unionPatch_shapes vacancyFrameSix.toVacancyOrbitFamily _

/-- Distinct keys or multiplicity slots are physically disjoint, regardless
of whether their price windows intersect. -/
theorem copy_apart {a b : MovingPatch} {k l : ℕ} (h : (a, k) ≠ (b, l)) :
    (copy x old late defect a k).apart (copy x old late defect b l) :=
  vacancyFramePatch_apart x _ _ (fun he => h (label.injective he))

private theorem apart_of_copies {I : Set ℝ} (V : Vacancy x I) (key : MovingPatch)
    (h : ∀ k, V.apart (copy x old late defect key k)) :
    V.apart (bank x old late defect key) := by
  constructor
  · rw [five_shapes, Set.disjoint_iUnion_right]
    exact fun k => (h k).1
  · rw [six_shapes, Set.disjoint_iUnion_right]
    exact fun k => (h k).2

private theorem apart_symm {I J : Set ℝ} {V : Vacancy x I} {W : Vacancy x J}
    (h : V.apart W) : W.apart V :=
  ⟨h.1.symm, h.2.symm⟩

/-- All old, late, and defect banks are pairwise apart in the order of
`BindingRanges.Moving.apart`. -/
theorem apart : Pairwise (fun a b =>
    (bank x old late defect a).apart (bank x old late defect b)) := by
  intro a b hab
  apply apart_of_copies
  intro l
  apply apart_symm
  apply apart_of_copies
  intro k
  exact copy_apart x old late defect (fun h => hab (congrArg Prod.fst h).symm)

/-- Each first binding bank is apart from every moving bank. -/
theorem firstApart (m d : ℕ) (key : MovingPatch) :
    (firstVacancy x m d).apart (bank x old late defect key) :=
  apart_of_copies x old late defect _ key fun k =>
    BindingVacancyBanks.firstMovingApart x m d _ (slot (key, k))

/-- Each assigned binding bank is apart from every moving bank. -/
theorem assignedApart (i m d : ℕ) (key : MovingPatch) :
    (assignedVacancy x i m d).apart (bank x old late defect key) :=
  apart_of_copies x old late defect _ key fun k =>
    BindingVacancyBanks.assignedMovingApart x i m d _ (slot (key, k))

/-- The moving bank is apart from the published emission family on every
emission window. -/
theorem emissionApart (key : MovingPatch) (I : Set ℝ) (j : ℕ) :
    (bank x old late defect key).apart (vacancyFramePatch x I (emissionLabel j)) := by
  apply apart_symm
  apply apart_of_copies
  intro k
  exact apart_symm x
    (vacancyFramePatch_apart x (key.window old late defect) I
      (BindingVacancyBanks.movingLabel_ne_emissionLabel (slot (key, k)) j))

/-- A single multiplicity copy retains its exact read in the corresponding bank. -/
theorem reads_copy (key : MovingPatch) (k : ℕ) {v : x.H.E}
    (hv : (copy x old late defect key k).reads v) : (bank x old late defect key).reads v := by
  refine ⟨hv.1, ?_, ?_⟩
  · filter_upwards [hv.2.1] with z hz
    intro σ hσ
    obtain ⟨he, hp, hs, hleg⟩ := hz σ hσ
    rw [five_shapes]
    exact ⟨he, hp, mem_iUnion.mpr ⟨k, hs⟩, hleg⟩
  · filter_upwards [hv.2.2] with z hz
    intro σ hσ
    obtain ⟨he, hp, hs, hleg⟩ := hz σ hσ
    rw [six_shapes]
    exact ⟨he, hp, mem_iUnion.mpr ⟨k, hs⟩, hleg⟩

/-- Norm sums of exact slot reads stay in the same moving bank.
The source's multiplicity index can be mapped into the allocated slots. -/
theorem reads_hasSum (key : MovingPatch) {ι : Type*} (index : ι → ℕ)
    {f : ι → x.H.E} {v : x.H.E} (h : HasSum f v)
    (hreads : ∀ k, (copy x old late defect key (index k)).reads (f k)) :
    (bank x old late defect key).reads v :=
  VacancyPatchBanks.reads_hasSum x (bank x old late defect key)
    (measurable_window old late defect key) h
    (fun k => reads_copy x old late defect key (index k) (hreads k))

end QG.Scalar.Binding.MovingVacancyBanks
