import QG.ScalarModel.BlackHoles.RecordTape

/-! Restrictions and recombination of the digit strings on a finite record tape. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.RecordTape

abbrev Digits (P : Tape) (A : P.Part) := ∀ i : ↥A, Fin (P.digits i)

def restrictTo (P : Tape) (A : P.Part) (x : P.String) : Digits P A :=
  fun i => x i

theorem restrictTo_eq_iff (P : Tape) (A : P.Part) (x y : P.String) :
    restrictTo P A x = restrictTo P A y ↔ identical P A x y := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i i.property

def cutEquiv (P : Tape) (A : P.Part) : P.String ≃ Digits P A × Digits P Aᶜ where
  toFun x := (restrictTo P A x, restrictTo P Aᶜ x)
  invFun z i :=
    if hi : i ∈ A then z.1 ⟨i, hi⟩ else z.2 ⟨i, Finset.mem_compl.mpr hi⟩
  left_inv x := by
    funext i
    by_cases hi : i ∈ A <;> simp [hi, restrictTo]
  right_inv z := by
    apply Prod.ext
    · funext i
      simp [restrictTo, i.property]
    · funext i
      simp [restrictTo, Finset.mem_compl.mp i.property]

def subCut {P : Tape} {A B : P.Part} (h : A ⊆ B) :
    Digits P B ≃ Digits P A × Digits P (B \ A) where
  toFun x := (fun i => x ⟨i, h i.property⟩,
    fun i => x ⟨i, (Finset.mem_sdiff.mp i.property).1⟩)
  invFun z i :=
    if hi : (i : Fin P.n) ∈ A then z.1 ⟨i, hi⟩
    else z.2 ⟨i, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
  left_inv x := by
    funext i
    by_cases hi : (i : Fin P.n) ∈ A <;> simp [hi]
  right_inv z := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      simp [(Finset.mem_sdiff.mp i.property).2]

theorem subCut_fst {P : Tape} {A B : P.Part} (h : A ⊆ B) (x : P.String) :
    (subCut h (restrictTo P B x)).1 = restrictTo P A x := rfl

theorem subCut_snd_eq_iff {P : Tape} {A B : P.Part} (h : A ⊆ B) (x y : P.String) :
    (subCut h (restrictTo P B x)).2 = (subCut h (restrictTo P B y)).2 ↔
      identical P (B \ A) x y :=
  restrictTo_eq_iff P (B \ A) x y

theorem digitsNonempty (P : Tape) (A : P.Part) : Nonempty (Digits P A) :=
  ⟨fun i => ⟨0, P.positive i⟩⟩

theorem identical_combine {P : Tape} {A B : P.Part} (h : A ⊆ B) (x y : P.String) :
    (identical P (B \ A) x y ∧ identical P Bᶜ x y) ↔ identical P Aᶜ x y := by
  constructor
  · rintro ⟨hdiff, hcompl⟩ i hi
    by_cases hB : i ∈ B
    · exact hdiff i (Finset.mem_sdiff.mpr ⟨hB, Finset.mem_compl.mp hi⟩)
    · exact hcompl i (Finset.mem_compl.mpr hB)
  · intro hcompl
    constructor
    · intro i hi
      exact hcompl i (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2)
    · intro i hi
      exact hcompl i (Finset.mem_compl.mpr fun hA => Finset.mem_compl.mp hi (h hA))

end QG.Scalar.Records
