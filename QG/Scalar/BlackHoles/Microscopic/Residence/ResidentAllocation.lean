import QG.Scalar.BlackHoles.Microscopic.Residence.ContactAddresses
import Mathlib.SetTheory.Cardinal.NatCard

/-! A common finite alphabet of resident addresses at each receiving level.
The dimension requirement is the precise integer residual-count bound. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} {d : Mesh s}

/-- Residents retain both the reflected word and the residual coordinate. -/
abbrev ResidentAddress (d : Mesh s) (I : Finset Bin) (l : ℕ) :=
  {p : IdleLaw.Word × ℕ // resident d l I p.1 p.2}

theorem index_coordinate_le (ν : IdleLaw.Word) (i : Bin) : i.2 * ν i ≤ index ν := by
  by_cases hi : i ∈ ν.support
  · exact Finset.single_le_sum (f := fun u => u.2 * ν u) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

private theorem resident_coordinate_le {I : Finset Bin} {l : ℕ}
    (hI : ∀ i ∈ I, 0 < i.2) (p : ResidentAddress d I l) (i : I) : p.val.1 i ≤ l := by
  have h := index_coordinate_le p.val.1 i
  have hi : 1 ≤ i.val.2 := hI i i.property
  have hc := Nat.mul_le_mul_right (p.val.1 i) hi
  exact (by simpa only [one_mul] using hc : p.val.1 i ≤ i.val.2 * p.val.1 i).trans
    (h.trans p.property.2.1)

private theorem residual_le_sum {I : Finset Bin} {l n : ℕ} (hn : n ≤ l) :
    residual d I n ≤ ∑ a ∈ Finset.range (l + 1), residual d I a :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

theorem residentAddress_finite (I : Finset Bin) (l : ℕ) (hI : ∀ i ∈ I, 0 < i.2) :
    Finite (ResidentAddress d I l) := by
  let encode (p : ResidentAddress d I l) :
      (I → Fin (l + 1)) × Fin (∑ a ∈ Finset.range (l + 1), residual d I a) :=
    (fun i => ⟨p.val.1 i, Nat.lt_succ_of_le (resident_coordinate_le hI p i)⟩,
      ⟨p.val.2, p.property.2.2.trans_le (residual_le_sum (Nat.sub_le ..))⟩)
  refine Finite.of_injective encode ?_
  intro p q he
  apply Subtype.ext
  apply Prod.ext
  · ext i
    by_cases hi : i ∈ I
    · exact congrArg (fun z => (z.1 ⟨i, hi⟩).val) he
    · have hp : i ∉ p.val.1.support := fun h => hi (p.property.1 h)
      have hq : i ∉ q.val.1.support := fun h => hi (q.property.1 h)
      rw [Finsupp.notMem_support_iff.mp hp, Finsupp.notMem_support_iff.mp hq]
  · exact congrArg (fun z => z.2.val) he

private def placeResident (I : Finset Bin) (l : ℕ) (hI : ∀ i ∈ I, 0 < i.2)
    (hfit : Nat.card (ResidentAddress d I l) ≤ dimension d l) :
    ResidentAddress d I l ↪ Fin (dimension d l) :=
  letI := residentAddress_finite (d := d) I l hI
  (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb hfit)

/-- Construct the canonical allocation from feasible dimensions and the
finite physical lists. The same address is reused whenever two parent
levels have the same list. -/
def allocationOfFit (I : ℕ → Finset Bin)
    (hI : ∀ m i, i ∈ I m ↔ listed d m i)
    (hfit : ∀ m l, Nat.card (ResidentAddress d (I m) l) ≤ dimension d l) :
    Allocation d := by
  let place (a : Finset Bin) (l : ℕ)
      (h : ∃ m, I m = a) : ResidentAddress d a l ↪ Fin (dimension d l) := by
    let m := Classical.choose h
    have hm : I m = a := Classical.choose_spec h
    rw [← hm]
    exact placeResident (I m) l (fun i hi => ((hI m i).mp hi).1) (hfit m l)
  let label (a : Finset Bin) (l : ℕ) (ν : IdleLaw.Word) (k : ℕ) :=
    if h : ∃ m, I m = a then
      if hr : resident d l a ν k then (place a l h ⟨(ν, k), hr⟩).val else 0
    else 0
  refine ⟨I, hI, label, ?_, ?_⟩
  · intro m l ν k hr
    unfold label
    rw [dite_eq_left ⟨m, rfl⟩, dite_eq_left hr]
    exact Fin.isLt _
  · intro m l ν k α j hν hα he
    unfold label at he
    simp only [dite_eq_left (show ∃ n, I n = I m from ⟨m, rfl⟩), dite_eq_left hν,
      dite_eq_left hα] at he
    have he' := (place (I m) l ⟨m, rfl⟩).injective (Fin.ext he)
    exact ⟨congrArg (fun v => v.val.1) he', congrArg (fun v => v.val.2) he'⟩

end QG.Scalar.Microscopic
