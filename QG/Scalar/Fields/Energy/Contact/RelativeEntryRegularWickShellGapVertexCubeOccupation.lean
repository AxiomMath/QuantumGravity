import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubePair
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeList
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns

/-! One physical occupation coordinate for each distinct mode of a cube summand. -/

noncomputable section

open Set Metric
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Oscillator

/-- The globally shared mode labels on a fixed dyadic subdivision. -/
structure WickVertexCubeLabel (N : ℕ) where
  ring : ℤ
  cell : {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}
  spin : Option Bool
  cosine : Axis → ℕ

/-- A fixed chart choice for each template cell, reused at every dyadic
scale and in all three slots. -/
structure WickVertexCubeFamily (N : ℕ) where
  positive : 0 < N
  patch : {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N} → WickVertexFramePatch
  core : ∀ i, wickVertexClosedCube (1 / (N : ℝ)) i.val ⊆ ball (patch i).center (patch i).bump.rIn

def WickVertexCubeFamily.mode {N : ℕ} (C : WickVertexCubeFamily N)
    (l : WickVertexCubeLabel N) : Amp :=
  wickVertexCubeMode (C.patch l.cell) ((2 : ℝ) ^ l.ring) (1 / (N : ℝ))
    l.cell.val l.spin l.cosine

theorem WickVertexCubeFamily.amplitude {N : ℕ} (C : WickVertexCubeFamily N)
    (l : WickVertexCubeLabel N) : Amplitude (C.mode l) :=
  wickVertexCubeMode_amplitude _ (by positivity) _ (C.core l.cell) _ _

private theorem wickVertexCubeFamily_cell_subset {N : ℕ} (hN : 0 < N)
    (r : ℤ) (i : {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}) :
    wickVertexHalfOpenCube (((2 : ℝ) ^ r) * (1 / (N : ℝ))) i.val ⊆
      wickVertexHalfOpenRing ((2 : ℝ) ^ r) := by
  rw [wickVertexHalfOpenRing_subdivision (by positivity) hN]
  simp only [one_div, ← div_eq_mul_inv]
  intro k hk
  exact mem_iUnion.mpr ⟨i.val, mem_iUnion.mpr ⟨i.property, hk⟩⟩

/-- One family is orthonormal under the exact physical Fock pairing. -/
theorem WickVertexCubeFamily.pair {N : ℕ} (C : WickVertexCubeFamily N)
    (l l' : WickVertexCubeLabel N) :
    pairAmp (C.mode l) (C.mode l') = if l = l' then 1 else 0 := by
  rcases l with ⟨r, i, b, n⟩
  rcases l' with ⟨r', i', b', n'⟩
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  by_cases hr : r = r'
  · subst r'
    by_cases hi : i = i'
    · subst i'
      simpa only [WickVertexCubeFamily.mode, Prod.mk.injEq, WickVertexCubeLabel.mk.injEq,
        true_and] using wickVertexCubeMode_pair (C.patch i) (by positivity : 0 < (2 : ℝ) ^ r)
          (by positivity : 0 < 1 / (N : ℝ)) i.val (C.core i) b b' n n'
    · have hd := wickVertexHalfOpenCube_disjoint
        (by positivity : 0 < (2 : ℝ) ^ r * (1 / (N : ℝ)))
        (fun h => hi (Subtype.ext h))
      rw [WickVertexCubeFamily.mode, WickVertexCubeFamily.mode,
        wickVertexCubeMode_pair_disjoint _ _ _ _ _ _ _ _ hd]
      simp [hi]
  · have hd := (wickVertexDyadicRing_disjoint hr).mono
      (wickVertexCubeFamily_cell_subset C.positive r i)
      (wickVertexCubeFamily_cell_subset C.positive r' i')
    rw [WickVertexCubeFamily.mode, WickVertexCubeFamily.mode,
      wickVertexCubeMode_pair_disjoint _ _ _ _ _ _ _ _ hd]
    simp [hr]

/-- The distinct modes in the three slots of one summand. -/
def wickVertexCubeDistinct {N : ℕ} (l : Fin 3 → WickVertexCubeLabel N) :
    Finset (WickVertexCubeLabel N) := Finset.univ.image l

abbrev wickVertexCubeDimension {N : ℕ} (l : Fin 3 → WickVertexCubeLabel N) : ℕ :=
  Fintype.card {x // x ∈ wickVertexCubeDistinct l}

private def wickVertexCubeEnumeration {N : ℕ} (l : Fin 3 → WickVertexCubeLabel N) :
    {x // x ∈ wickVertexCubeDistinct l} ≃ Fin (wickVertexCubeDimension l) :=
  Fintype.equivFin _

/-- Repeated physical labels are assigned the same occupation coordinate. -/
def wickVertexCubeSlot {N : ℕ} (l : Fin 3 → WickVertexCubeLabel N) (j : Fin 3) :
    Fin (wickVertexCubeDimension l) :=
  wickVertexCubeEnumeration l ⟨l j, Finset.mem_image_of_mem l (Finset.mem_univ j)⟩

theorem wickVertexCubeSlot_eq_iff {N : ℕ} (l : Fin 3 → WickVertexCubeLabel N) (j k : Fin 3) :
    wickVertexCubeSlot l j = wickVertexCubeSlot l k ↔ l j = l k := by
  rw [wickVertexCubeSlot, wickVertexCubeSlot, Equiv.apply_eq_iff_eq]
  exact Subtype.ext_iff

theorem wickVertexCubeSlot_surjective {N : ℕ} (l : Fin 3 → WickVertexCubeLabel N) :
    Function.Surjective (wickVertexCubeSlot l) := by
  intro a
  let x := (wickVertexCubeEnumeration l).symm a
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp x.property
  refine ⟨j, (wickVertexCubeEnumeration l).symm.injective ?_⟩
  rw [wickVertexCubeSlot, Equiv.symm_apply_apply]
  exact Subtype.ext hj

def wickVertexCubeModes {N : ℕ} (C : WickVertexCubeFamily N) (l : Fin 3 → WickVertexCubeLabel N)
    (a : Fin (wickVertexCubeDimension l)) : Amp :=
  C.mode ((wickVertexCubeEnumeration l).symm a).val

theorem wickVertexCubeModes_slot {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (j : Fin 3) :
    wickVertexCubeModes C l (wickVertexCubeSlot l j) = C.mode (l j) := by
  simp only [wickVertexCubeModes, wickVertexCubeSlot, Equiv.symm_apply_apply]

theorem wickVertexCubeModes_pair {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (a b : Fin (wickVertexCubeDimension l)) :
    pairAmp (wickVertexCubeModes C l a) (wickVertexCubeModes C l b) = if a = b then 1 else 0 := by
  rw [wickVertexCubeModes, wickVertexCubeModes, C.pair, ← Subtype.ext_iff, Equiv.apply_eq_iff_eq]
  split <;> rfl

/-- Physical occupation columns with the actual distinct-mode count.
The orthogonal remainder is the unrestricted remainder from the physical
Fock occupation construction. -/
def wickVertexCubeColumns {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {H : Hilbert} (S : Sectors H) :
    Columns H (Occupation (wickVertexCubeDimension l)) :=
  relativeEntry_wickOccupationColumns S (wickVertexCubeModes C l)
    (fun _ => C.amplitude _) (wickVertexCubeModes_pair C l)

end QG.Scalar.Fields
