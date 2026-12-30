import QG.ScalarModel.BlackHoles.RecordTape
import QG.Witness.Split
import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.Scalar.BlackHoles.Records.Memory.Digits

/-! Every subset acts on the very same tape, including at empty and tied cuts. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.RecordTape Witness

variable (P : Tape)

def tapeSplit (A : P.Part) : Split (Register (Digits P A)) (Register (Digits P Aᶜ)) P.H :=
  registerSplit (cutEquiv P A)

theorem tapeSplit_ket (A : P.Part) (x : P.String) :
    (tapeSplit P A).pair (ket (restrictTo P A x)) (ket (restrictTo P Aᶜ x)) = ket x :=
  registerSplit_ket (cutEquiv P A) x

private theorem tapeAlgebra {β : Type} [Fintype β] [Nonempty β] (A : P.Part)
    (J : Split (Register (Digits P A)) (Register β) P.H)
    (f : P.String → β) (hf : ∀ x y, f x = f y ↔ identical P Aᶜ x y)
    (hJ : ∀ x, J.pair (ket (restrictTo P A x)) (ket (f x)) = ket x) :
    Set.range J.left.pull = P.algebra A := by
  have hu (x y : P.String) :
      J.left.pull (mu (restrictTo P A x) (restrictTo P A y)) = blockUnit P A x y := by
    apply op_ext_ket
    intro u v
    rw [blockEntry, ← hJ u, ← hJ v, J.first, J.inner, ketEntry, ket_inner]
    simp only [restrictTo_eq_iff, hf, ite_mul, one_mul, zero_mul]
    split_ifs <;> simp_all only <;> tauto
  let z := Classical.arbitrary β
  rw [generated_left J (ket z) ((EuclideanSpace.basisFun β ℂ).norm_eq_one z), Tape.algebra]
  congr 1
  have hs : Function.Surjective (restrictTo P A) := by
    intro a
    let w := Classical.choice (digitsNonempty P Aᶜ)
    exact ⟨(cutEquiv P A).symm (a,w),
      congrArg Prod.fst ((cutEquiv P A).apply_symm_apply (a,w))⟩
  ext T
  constructor
  · rintro ⟨i,j,rfl⟩
    obtain ⟨x,rfl⟩ := hs i
    obtain ⟨y,rfl⟩ := hs j
    exact ⟨x,y,hu x y⟩
  · rintro ⟨x,y,rfl⟩
    exact ⟨_,_,(hu x y).symm⟩

theorem tape_left (A : P.Part) :
    Set.range (tapeSplit P A).left.pull = P.algebra A := by
  let := digitsNonempty P Aᶜ
  exact tapeAlgebra P A (tapeSplit P A) (restrictTo P Aᶜ) (restrictTo_eq_iff P Aᶜ)
    (tapeSplit_ket P A)

theorem tape_right (A : P.Part) :
    Set.range (tapeSplit P A).right.pull = P.algebra Aᶜ := by
  let := digitsNonempty P A
  refine tapeAlgebra P Aᶜ (swapLegs (tapeSplit P A)) (restrictTo P A) ?_ (tapeSplit_ket P A)
  intro x y
  rw [compl_compl, restrictTo_eq_iff]

def canonicalMarginals : Marginals P where
  H A := Register (Digits P A)
  K A := Register (Digits P Aᶜ)
  split := tapeSplit P
  left := tape_left P
  right := tape_right P

theorem read_entry (A : P.Part) (T : Op (Register (Digits P A))) (u v : P.String) :
    ⟪ket u, (canonicalMarginals P).read A T (ket v)⟫_ℂ =
      if identical P Aᶜ u v then
        ⟪ket (restrictTo P A u), T (ket (restrictTo P A v))⟫_ℂ else 0 := by
  rw [← tapeSplit_ket P A u, ← tapeSplit_ket P A v]
  change ⟪_, (tapeSplit P A).left.pull T _⟫_ℂ = _
  rw [(tapeSplit P A).first, (tapeSplit P A).inner, ket_inner]
  simp only [restrictTo_eq_iff, mul_ite, mul_one, mul_zero]

variable {P} {A B : P.Part}

def restriction (h : A ⊆ B) : Channel ((canonicalMarginals P).H B)
    ((canonicalMarginals P).H A) :=
  (registerSplit (subCut h)).left

theorem read_restriction (h : A ⊆ B) (T : Op ((canonicalMarginals P).H A)) :
    (canonicalMarginals P).read A T =
      (canonicalMarginals P).read B ((restriction h).pull T) := by
  apply op_ext_ket
  intro u v
  refine (read_entry P A T u v).trans (Eq.trans ?_
    (read_entry P B ((restriction h).pull T) u v).symm)
  change Op (Register (Digits P A)) at T
  have he := registerSplit_entry (subCut h) T (restrictTo P B u) (restrictTo P B v)
  simp only [subCut_fst, subCut_snd_eq_iff] at he
  erw [restriction, he, ← identical_combine h]
  split_ifs <;> tauto

theorem nestedChannel (h : A ⊆ B) :
    let d := canonicalMarginals P
    ∃ C : Channel (d.H B) (d.H A), ∀ X, d.read A X = d.read B (C.pull X) :=
  ⟨restriction h, read_restriction h⟩

theorem past_restriction (P : Tape) {s t : ℝ} (h : s ≤ t)
    (X : Op ((canonicalMarginals P).H (P.through s))) :
    (canonicalMarginals P).past s X =
      (canonicalMarginals P).past t ((restriction (nested P h)).pull X) :=
  read_restriction (nested P h) X

end QG.Scalar.Records
