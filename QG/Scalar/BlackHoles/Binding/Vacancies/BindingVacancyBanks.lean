import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadSupport
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingMesh
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks
import Mathlib.Data.Nat.Pairing

/-! Framed vacancy banks on the canonical first and assigned binding strips.
Three residue classes allocate labels to the two chains and to later emission. -/

noncomputable section

open Set QG.ScalarModel QG.Canonical.BindingRanges

namespace QG.Scalar.Binding.BindingVacancyBanks

variable {c : Constants}

private def pair : (ℕ × ℕ) ↪ ℕ where
  toFun q := Nat.pair q.1 q.2
  inj' _ _ h := Prod.ext (Nat.pair_eq_pair.mp h).1 (Nat.pair_eq_pair.mp h).2

/-- A first-chain label records the source row, copy depth and internal slot. -/
def firstLabel : ((ℕ × ℕ) × ℕ) ↪ ℕ where
  toFun q := 3 * pair (pair q.1, q.2)
  inj' a b h := by
    change 3 * pair (pair a.1, a.2) = 3 * pair (pair b.1, b.2) at h
    have hp : pair (pair a.1, a.2) = pair (pair b.1, b.2) := by omega
    obtain ⟨hlevel, hslot⟩ := Prod.mk.inj (pair.injective hp)
    exact Prod.ext (pair.injective hlevel) hslot

/-- An assigned-chain label also records the assigned strip. -/
def assignedLabel : ((ℕ × ℕ × ℕ) × ℕ) ↪ ℕ where
  toFun q := 6 * pair (pair (q.1.1, pair q.1.2), q.2) + 1
  inj' a b h := by
    change 6 * pair (pair (a.1.1, pair a.1.2), a.2) + 1 =
      6 * pair (pair (b.1.1, pair b.1.2), b.2) + 1 at h
    have hp : pair (pair (a.1.1, pair a.1.2), a.2) =
        pair (pair (b.1.1, pair b.1.2), b.2) := by omega
    obtain ⟨hlevel, hslot⟩ := Prod.mk.inj (pair.injective hp)
    obtain ⟨hstrip, hrowDepth⟩ := Prod.mk.inj (pair.injective hlevel)
    exact Prod.ext (Prod.ext hstrip (pair.injective hrowDepth)) hslot

/-- The assigned bank retains both the refined price bin and its internal copy index. -/
def assignedSlot (i : ℕ) : (Fin (BindingMesh.count i) × ℕ) ↪ ℕ where
  toFun q := pair (q.1.val, q.2)
  inj' _ _ h := by
    obtain ⟨hbin, hcopy⟩ := Prod.mk.inj (pair.injective h)
    exact Prod.ext (Fin.ext hbin) hcopy

/-- Infinitely many framed labels reserved for emission on its own energy windows. -/
def emissionLabel : ℕ ↪ ℕ where
  toFun k := 3 * k + 2
  inj' a b h := by
    change 3 * a + 2 = 3 * b + 2 at h
    omega

theorem firstLabel_ne_assignedLabel (a : (ℕ × ℕ) × ℕ) (b : (ℕ × ℕ × ℕ) × ℕ) :
    firstLabel a ≠ assignedLabel b := by
  change 3 * pair (pair a.1, a.2) ≠ 6 * pair (pair (b.1.1, pair b.1.2), b.2) + 1
  omega

theorem firstLabel_ne_emissionLabel (a : (ℕ × ℕ) × ℕ) (k : ℕ) :
    firstLabel a ≠ emissionLabel k := by
  change 3 * pair (pair a.1, a.2) ≠ 3 * k + 2
  omega

theorem assignedLabel_ne_emissionLabel (a : (ℕ × ℕ × ℕ) × ℕ) (k : ℕ) :
    assignedLabel a ≠ emissionLabel k := by
  change 6 * pair (pair (a.1.1, pair a.1.2), a.2) + 1 ≠ 3 * k + 2
  omega

/-- The other half of the assigned residue class is available for the
old-defect and occupied successor copies. -/
def movingLabel : ℕ ↪ ℕ where
  toFun k := 6 * k + 4
  inj' a b h := by
    change 6 * a + 4 = 6 * b + 4 at h
    omega

theorem firstLabel_ne_movingLabel (a : (ℕ × ℕ) × ℕ) (k : ℕ) :
    firstLabel a ≠ movingLabel k := by
  change 3 * pair (pair a.1, a.2) ≠ 6 * k + 4
  omega

theorem assignedLabel_ne_movingLabel (a : (ℕ × ℕ × ℕ) × ℕ) (k : ℕ) :
    assignedLabel a ≠ movingLabel k := by
  change 6 * pair (pair (a.1.1, pair a.1.2), a.2) + 1 ≠ 6 * k + 4
  omega

theorem movingLabel_ne_emissionLabel (j k : ℕ) : movingLabel j ≠ emissionLabel k := by
  change 6 * j + 4 ≠ 3 * k + 2
  omega

variable (x : Realized c)

private def firstLevelStrip (a : ℕ × ℕ) : ℕ := BindingHeadSupport.firstStrip a.1

/-- The vacancy for level `j + 1` of the first chain of row `m`. -/
def firstVacancy (m j : ℕ) : Vacancy x (stripWindow (BindingHeadSupport.firstStrip m)) := by
  let bank := VacancyPatchBanks.bank x firstLevelStrip firstLabel (m, j)
  exact bank

/-- The vacancy for level `j` of row `m` in assigned strip `i`. -/
def assignedVacancy (i m j : ℕ) : Vacancy x (stripWindow i) :=
  VacancyPatchBanks.bank x Prod.fst assignedLabel (i, m, j)

theorem firstApart : Pairwise (fun a b : ℕ × ℕ =>
    (firstVacancy x a.1 a.2).apart (firstVacancy x b.1 b.2)) :=
  VacancyPatchBanks.apart x firstLevelStrip firstLabel

theorem assignedApart : Pairwise (fun a b : ℕ × ℕ × ℕ =>
    (assignedVacancy x a.1 a.2.1 a.2.2).apart (assignedVacancy x b.1 b.2.1 b.2.2)) :=
  VacancyPatchBanks.apart x Prod.fst assignedLabel

theorem across (m n i j k : ℕ) : (firstVacancy x m j).apart (assignedVacancy x i n k) :=
  VacancyPatchBanks.apart_of_labels x firstLevelStrip firstLabel Prod.fst assignedLabel (m, j) (i, n, k)
    (fun l r => firstLabel_ne_assignedLabel ((m, j), l) ((i, n, k), r))

private theorem bank_apart_patch {α β : Type*} (strip : α → ℕ) (label : (α × β) ↪ ℕ)
    (a : α) (I : Set ℝ) (k : ℕ) (h : ∀ b, label (a, b) ≠ k) :
    (VacancyPatchBanks.bank x strip label a).apart (vacancyFramePatch x I k) := by
  constructor
  · rw [VacancyPatchBanks.five_shapes]
    apply Set.disjoint_left.mpr
    intro y hy hz
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp (vacancyFramePatch_apart x (stripWindow (strip a)) I (h b)).1 hb hz
  · rw [VacancyPatchBanks.six_shapes]
    apply Set.disjoint_left.mpr
    intro y hy hz
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp (vacancyFramePatch_apart x (stripWindow (strip a)) I (h b)).2 hb hz

theorem firstEmissionApart (m j : ℕ) (I : Set ℝ) (k : ℕ) :
    (firstVacancy x m j).apart (vacancyFramePatch x I (emissionLabel k)) :=
  bank_apart_patch x firstLevelStrip firstLabel (m, j) I
    (emissionLabel k) (fun l => firstLabel_ne_emissionLabel ((m, j), l) k)

theorem assignedEmissionApart (i m j : ℕ) (I : Set ℝ) (k : ℕ) :
    (assignedVacancy x i m j).apart (vacancyFramePatch x I (emissionLabel k)) :=
  bank_apart_patch x Prod.fst assignedLabel (i, m, j) I
    (emissionLabel k) (fun l => assignedLabel_ne_emissionLabel ((i, m, j), l) k)

theorem firstMovingApart (m j : ℕ) (I : Set ℝ) (k : ℕ) :
    (firstVacancy x m j).apart (vacancyFramePatch x I (movingLabel k)) :=
  bank_apart_patch x firstLevelStrip firstLabel (m, j) I
    (movingLabel k) (fun l => firstLabel_ne_movingLabel ((m, j), l) k)

theorem assignedMovingApart (i m j : ℕ) (I : Set ℝ) (k : ℕ) :
    (assignedVacancy x i m j).apart (vacancyFramePatch x I (movingLabel k)) :=
  bank_apart_patch x Prod.fst assignedLabel (i, m, j) I
    (movingLabel k) (fun l => assignedLabel_ne_movingLabel ((i, m, j), l) k)

theorem emissionApart (I J : Set ℝ) {j k : ℕ} (h : j ≠ k) :
    (vacancyFramePatch x I (emissionLabel j)).apart (vacancyFramePatch x J (emissionLabel k)) :=
  vacancyFramePatch_apart x I J (fun hlabel => h (emissionLabel.injective hlabel))

theorem first_reads_copy (m j k : ℕ) {v : x.H.E}
    (hv : (vacancyFramePatch x (stripWindow (BindingHeadSupport.firstStrip m))
      (firstLabel ((m, j), k))).reads v) : (firstVacancy x m j).reads v :=
  VacancyPatchBanks.reads_copy x firstLevelStrip firstLabel (m, j) k hv

theorem assigned_reads_copy (i m j : ℕ) (p : Fin (BindingMesh.count i) × ℕ) {v : x.H.E}
    (hv : (vacancyFramePatch x (stripWindow i)
      (assignedLabel ((i, m, j), assignedSlot i p))).reads v) : (assignedVacancy x i m j).reads v :=
  VacancyPatchBanks.reads_copy x Prod.fst assignedLabel (i, m, j) (assignedSlot i p) hv

theorem first_reads_hasSum (m j : ℕ) {f : ℕ → x.H.E} {v : x.H.E} (h : HasSum f v)
    (hreads : ∀ k, (vacancyFramePatch x (stripWindow (BindingHeadSupport.firstStrip m))
      (firstLabel ((m, j), k))).reads (f k)) : (firstVacancy x m j).reads v :=
  VacancyPatchBanks.bank_reads_hasSum x firstLevelStrip firstLabel (m, j) h hreads

theorem assigned_reads_hasSum (i m j : ℕ) {f : Fin (BindingMesh.count i) × ℕ → x.H.E}
    {v : x.H.E} (h : HasSum f v)
    (hreads : ∀ p, (vacancyFramePatch x (stripWindow i)
      (assignedLabel ((i, m, j), assignedSlot i p))).reads (f p)) :
    (assignedVacancy x i m j).reads v :=
  VacancyPatchBanks.reads_hasSum x (assignedVacancy x i m j) measurableSet_Ico h
    (fun p => assigned_reads_copy x i m j p (hreads p))

end QG.Scalar.Binding.BindingVacancyBanks
