import QG.Scalar.Scattering.Trees.Vertices.JetMetric
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sublists

/-! Bottom-up tables for the inverse metric, determinant, and volume factor. -/

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι]

/-- A metric jet row stores the inverse entries as evaluated scalars, together with
its determinant and volume coefficient. -/
structure MetricJetRow (K : Type) where
  inverseEntries : Vector (Vector K 4) 4
  determinant : K
  volume : K

abbrev MetricJetTable (ι K : Type) := List (Finset ι × MetricJetRow K)

namespace MetricJetRow

/-- Read a matrix from its stored rows. -/
def inverse (r : MetricJetRow K) : Matrix Index Index K :=
  fun i j => r.inverseEntries[i.val][j.val]

private def packInverse (M : Matrix Index Index K) : Vector (Vector K 4) 4 :=
  Vector.ofFn fun i => Vector.ofFn fun j => M i j

@[simp]
private theorem inverse_pack (M : Matrix Index Index K) (det vol : K) :
    (MetricJetRow.mk (packInverse M) det vol).inverse = M := by
  ext i j
  simp [inverse, packInverse]

end MetricJetRow

namespace MetricJetTable

variable [Zero K]

/-- Read inverse-metric data from a subset row. -/
def inverse (table : MetricJetTable ι K) (A : Finset ι) : Matrix Index Index K :=
  ((table.lookup A).map MetricJetRow.inverse).getD 0

/-- Read determinant data from a subset row. -/
def determinant (table : MetricJetTable ι K) (A : Finset ι) : K :=
  ((table.lookup A).map MetricJetRow.determinant).getD 0

/-- Read volume data from a subset row. -/
def volume (table : MetricJetTable ι K) (A : Finset ι) : K :=
  ((table.lookup A).map MetricJetRow.volume).getD 0

end MetricJetTable

/-- Enumerate subsets of the given slots in nondecreasing cardinality. -/
private def metricJetSubsets (slots : List ι) : List (Finset ι) :=
  (slots.sublists.map List.toFinset).mergeSort fun A B => A.card ≤ B.card

private theorem mem_metricJetSubsets {slots : List ι} {A : Finset ι} :
    A ∈ metricJetSubsets slots ↔ A ⊆ slots.toFinset := by
  rw [metricJetSubsets, (List.mergeSort_perm _ _).mem_iff, List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩ i hi
    exact List.mem_toFinset.mpr ((List.mem_sublists.mp hl).subset (List.mem_toFinset.mp hi))
  · intro hA
    let l := slots.filter fun i => i ∈ A
    refine ⟨l, List.mem_sublists.mpr List.filter_sublist, ?_⟩
    ext i
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hi => ⟨List.mem_toFinset.mp (hA hi), hi⟩⟩

private theorem metricJetSubsets_ordered (slots : List ι) :
    (metricJetSubsets slots).Pairwise (fun A B => A.card ≤ B.card) := by
  unfold metricJetSubsets
  simpa only [decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun A B : Finset ι => decide (A.card ≤ B.card))
      (fun _ _ _ h₁ h₂ => decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
      (fun A B => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total A.card B.card)
      (slots.sublists.map List.toFinset)

variable [CommRing K]

private def metricJetTableRow (half : K) (g : Finset ι → Matrix Index Index K)
    (table : MetricJetTable ι K) (A : Finset ι) : MetricJetRow K :=
  let d := metricDeterminantJet g A
  if A.Nonempty then
    ⟨MetricJetRow.packInverse (-(∑ B ∈ A.ssubsets, table.inverse B * g (A \ B)) * metricEta),
      d, (-d - ∑ B ∈ A.ssubsets.erase ∅, table.volume B * table.volume (A \ B)) * half⟩
  else ⟨MetricJetRow.packInverse metricEta, d, 1⟩

private def fillMetricJetTable (half : K) (g : Finset ι → Matrix Index Index K) :
    List (Finset ι) → MetricJetTable ι K → MetricJetTable ι K
  | [], table => table
  | A :: todo, table =>
    fillMetricJetTable half g todo ((A, metricJetTableRow half g table A) :: table)

/-- Fill the metric table for all subsets of the supplied slots. -/
def buildMetricJetTableOn (half : K) (g : Finset ι → Matrix Index Index K)
    (slots : List ι) : MetricJetTable ι K :=
  fillMetricJetTable half g (metricJetSubsets slots) []

private def referenceMetricJetRow (half : K) (g : Finset ι → Matrix Index Index K)
    (A : Finset ι) : MetricJetRow K :=
  ⟨MetricJetRow.packInverse (inverseMetricJet g A), metricDeterminantJet g A,
    volumeFactorJetWithHalf half (metricDeterminantJet g) A⟩

private theorem metricJetTableRow_eq (half : K) (g : Finset ι → Matrix Index Index K)
    (table : MetricJetTable ι K) (A : Finset ι)
    (hlower : ∀ B ⊂ A, table.lookup B = some (referenceMetricJetRow half g B)) :
    metricJetTableRow half g table A = referenceMetricJetRow half g A := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [metricJetTableRow, referenceMetricJetRow]
  have hinverse (B : Finset ι) (hB : B ⊂ A) : table.inverse B = inverseMetricJet g B := by
    simp [MetricJetTable.inverse, hlower B hB, referenceMetricJetRow]
  have hvolume (B : Finset ι) (hB : B ⊂ A) :
      table.volume B = volumeFactorJetWithHalf half (metricDeterminantJet g) B := by
    simp [MetricJetTable.volume, hlower B hB, referenceMetricJetRow]
  have hinverseSum :
      (∑ B ∈ A.ssubsets, table.inverse B * g (A \ B)) =
        ∑ B ∈ A.ssubsets, inverseMetricJet g B * g (A \ B) :=
    Finset.sum_congr rfl fun B hB => by rw [hinverse B (Finset.mem_ssubsets.mp hB)]
  have hvolumeSum :
      (∑ B ∈ A.ssubsets.erase ∅, table.volume B * table.volume (A \ B)) =
        ∑ B ∈ A.ssubsets.erase ∅, volumeFactorJetWithHalf half (metricDeterminantJet g) B *
          volumeFactorJetWithHalf half (metricDeterminantJet g) (A \ B) := by
    refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨hB0, hBproper⟩ := Finset.mem_erase.mp hB
    have hBA := Finset.mem_ssubsets.mp hBproper
    have hcomp := Finset.sdiff_ssubset hBA.subset (Finset.nonempty_iff_ne_empty.mpr hB0)
    rw [hvolume B hBA, hvolume (A \ B) hcomp]
  simp only [metricJetTableRow, referenceMetricJetRow, ite_eq_left hA, hinverseSum, hvolumeSum,
    inverseMetricJet_nonempty g A hA, volumeFactorJetWithHalf_nonempty half (metricDeterminantJet g) A hA]

private theorem lookup_fillMetricJetTable (half : K) (g : Finset ι → Matrix Index Index K)
    (domain : Finset ι) (todo : List (Finset ι)) (table : MetricJetTable ι K)
    (horder : todo.Pairwise (fun A B => A.card ≤ B.card))
    (htodo : ∀ A ∈ todo, A ⊆ domain)
    (hfilled : ∀ A ⊆ domain, A ∉ todo → table.lookup A = some (referenceMetricJetRow half g A)) :
    ∀ A ⊆ domain, (fillMetricJetTable half g todo table).lookup A = some (referenceMetricJetRow half g A) := by
  induction todo generalizing table with
  | nil => exact fun A hA => hfilled A hA (by simp)
  | cons B todo ih =>
    obtain ⟨hbefore, hsorted⟩ := List.pairwise_cons.mp horder
    have hB := htodo B (List.mem_cons_self ..)
    have hlower (C : Finset ι) (hCB : C ⊂ B) :
        table.lookup C = some (referenceMetricJetRow half g C) := by
      apply hfilled C (hCB.subset.trans hB)
      intro hC
      rcases List.mem_cons.mp hC with rfl | hC
      · exact (lt_irrefl _) hCB
      · exact (not_lt_of_ge (hbefore C hC)) (Finset.card_lt_card hCB)
    have hrow := metricJetTableRow_eq half g table B hlower
    rw [fillMetricJetTable]
    refine ih _ hsorted (fun A hA => htodo A (List.mem_cons_of_mem B hA)) ?_
    intro A hA hNotTodo
    by_cases hAB : A = B
    · subst A
      simpa using hrow
    · simpa only [List.lookup_cons, beq_false_of_ne hAB] using
        hfilled A hA (by simpa [List.mem_cons, hAB] using hNotTodo)

private theorem lookup_buildMetricJetTableOn (half : K) (g : Finset ι → Matrix Index Index K)
    (slots : List ι) (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    (buildMetricJetTableOn half g slots).lookup A = some (referenceMetricJetRow half g A) :=
  lookup_fillMetricJetTable half g slots.toFinset (metricJetSubsets slots) []
    (metricJetSubsets_ordered slots) (fun _ hB => mem_metricJetSubsets.mp hB)
    (fun _ hB hnot => (hnot (mem_metricJetSubsets.mpr hB)).elim) A hA

theorem buildMetricJetTableOn_inverse (half : K) (g : Finset ι → Matrix Index Index K)
    (slots : List ι) (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    (buildMetricJetTableOn half g slots).inverse A = inverseMetricJet g A := by
  simp [MetricJetTable.inverse, lookup_buildMetricJetTableOn half g slots A hA, referenceMetricJetRow]

theorem buildMetricJetTableOn_determinant (half : K) (g : Finset ι → Matrix Index Index K)
    (slots : List ι) (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    (buildMetricJetTableOn half g slots).determinant A = metricDeterminantJet g A := by
  simp [MetricJetTable.determinant, lookup_buildMetricJetTableOn half g slots A hA, referenceMetricJetRow]

theorem buildMetricJetTableOn_volume (half : K) (g : Finset ι → Matrix Index Index K)
    (slots : List ι) (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    (buildMetricJetTableOn half g slots).volume A =
      volumeFactorJetWithHalf half (metricDeterminantJet g) A := by
  simp [MetricJetTable.volume, lookup_buildMetricJetTableOn half g slots A hA, referenceMetricJetRow]

section AllSlots

variable [Fintype ι] [LinearOrder ι]

/-- Fill the metric table for all subsets of a finite ordered slot type. -/
def buildMetricJetTable (half : K) (g : Finset ι → Matrix Index Index K) : MetricJetTable ι K :=
  buildMetricJetTableOn half g (Finset.univ.sort (· ≤ ·))

@[simp]
theorem buildMetricJetTable_inverse (half : K) (g : Finset ι → Matrix Index Index K) (A : Finset ι) :
    (buildMetricJetTable half g).inverse A = inverseMetricJet g A :=
  buildMetricJetTableOn_inverse half g _ A (by simp)

@[simp]
theorem buildMetricJetTable_determinant (half : K) (g : Finset ι → Matrix Index Index K) (A : Finset ι) :
    (buildMetricJetTable half g).determinant A = metricDeterminantJet g A :=
  buildMetricJetTableOn_determinant half g _ A (by simp)

@[simp]
theorem buildMetricJetTable_volume (half : K) (g : Finset ι → Matrix Index Index K) (A : Finset ι) :
    (buildMetricJetTable half g).volume A = volumeFactorJetWithHalf half (metricDeterminantJet g) A :=
  buildMetricJetTableOn_volume half g _ A (by simp)

end AllSlots
end QG.Scalar.Scattering
