import QG.Scalar.BlackHoles.Records.Outgoing.ClosedColumnGates
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Unitary block matrices on a column family with arbitrary spectator Gram kernels. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records
open ScalarModel
set_option backward.isDefEq.respectTransparency false

variable {H : Hilbert} {β S : Type*} {ι : β → Type*} [∀ b, Fintype (ι b)]
variable [DecidableEq β] [∀ b, DecidableEq (ι b)]

private theorem matrix_column_pair {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M ∈ Matrix.unitaryGroup n ℂ) (i j : n) :
    (∑ k, conj (M k i) * M k j) = if i = j then 1 else 0 := by
  have h := congrArg (fun N : Matrix n n ℂ => N i j) (Matrix.mem_unitaryGroup_iff'.mp hM)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

private theorem matrix_row_pair {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M ∈ Matrix.unitaryGroup n ℂ) (i j : n) :
    (∑ k, M i k * conj (M j k)) = if i = j then 1 else 0 := by
  have h := congrArg (fun N : Matrix n n ℂ => N i j) (Matrix.mem_unitaryGroup_iff.mp hM)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-- Act by a finite matrix on the discrete coordinate, leaving the common
spectator vector in the same entry of the column family. -/
def coordinateAction (v : (Σ b, ι b) → S → H.E) (M : ∀ b, Matrix (ι b) (ι b) ℂ)
    (i : Σ b, ι b) (a : S) : H.E :=
  ∑ j, M i.1 j i.2 • v ⟨i.1, j⟩ a

/-- Each block can use a different matrix and dimension. The spectator
Gram factor may even depend on the block. -/
theorem coordinateAction_inner (v : (Σ b, ι b) → S → H.E)
    (g : β → S → S → ℂ)
    (hv : ∀ i j a b, ⟪v i a, v j b⟫_ℂ = if i = j then g i.1 a b else 0)
    (M : ∀ b, Matrix (ι b) (ι b) ℂ) (hM : ∀ b, M b ∈ Matrix.unitaryGroup (ι b) ℂ)
    (i j : Σ b, ι b) (a b : S) :
    ⟪coordinateAction v M i a, coordinateAction v M j b⟫_ℂ = ⟪v i a, v j b⟫_ℂ := by
  obtain ⟨p,i⟩ := i
  obtain ⟨q,j⟩ := j
  rw [hv]
  simp only [coordinateAction, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  by_cases hp : p = q
  · subst q
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
    calc
      _ = ∑ k, (conj (M p k i) * M p k j) * g p a b := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun l _ hl => by
          rw [hv, ite_eq_right (fun h => hl (Sigma.mk.inj_iff.mp h).2.eq), mul_zero])]
        rw [hv, ite_eq_left rfl]
        change M p k j * (conj (M p k i) * g p a b) = _
        ring
      _ = _ := by
        rw [← Finset.sum_mul, matrix_column_pair _ (hM p)]
        split <;> simp
  · rw [ite_eq_right (fun h => hp (congrArg Sigma.fst h))]
    apply Finset.sum_eq_zero
    intro k _
    rw [Finset.sum_eq_zero (fun l _ => ?_), mul_zero]
    rw [hv, ite_eq_right (fun h => hp (congrArg Sigma.fst h)), mul_zero]

omit [DecidableEq β] in
private theorem coordinateAction_inverse (v : (Σ b, ι b) → S → H.E)
    (M : ∀ b, Matrix (ι b) (ι b) ℂ) (hM : ∀ b, M b ∈ Matrix.unitaryGroup (ι b) ℂ)
    (b : β) (i : ι b) (a : S) :
    ∑ j, conj (M b i j) • coordinateAction v M ⟨b, j⟩ a = v ⟨b, i⟩ a := by
  simp only [coordinateAction, Finset.smul_sum, smul_smul]
  let m := fun j k : ι b => (conj (M b i j) * M b k j) • v ⟨b,k⟩ a
  change (∑ j, ∑ k, m j k) = _
  calc
    _ = ∑ k, ∑ j, m j k := Finset.sum_comm
    _ = ∑ k, (if k = i then (1 : ℂ) else 0) • v ⟨b,k⟩ a := by
      apply Finset.sum_congr rfl
      intro k _
      have hm : (∑ j, m j k) = (∑ j, M b k j * conj (M b i j)) • v ⟨b,k⟩ a := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ => congrArg (fun z : ℂ => z • v ⟨b,k⟩ a)
          (mul_comm _ _)
      rw [hm, matrix_row_pair (M b) (hM b)]
    _ = _ := by simp [ite_smul]

/-- Realize all prescribed blocks on the actual ambient Hilbert space and
fix its entire unused complement. -/
theorem coordinateUnitary_exists (v : (Σ b, ι b) → S → H.E)
    (g : β → S → S → ℂ)
    (hv : ∀ i j a b, ⟪v i a, v j b⟫_ℂ = if i = j then g i.1 a b else 0)
    (M : ∀ b, Matrix (ι b) (ι b) ℂ) (hM : ∀ b, M b ∈ Matrix.unitaryGroup (ι b) ℂ) :
    ∃ U : Unitary H H,
      (∀ i a, U (v i a) = coordinateAction v M i a) ∧
      ∀ w, (∀ i a, ⟪v i a, w⟫_ℂ = 0) → U w = w := by
  let f := fun z : (Σ b, ι b) × S => v z.1 z.2
  let k := fun z : (Σ b, ι b) × S => coordinateAction v M z.1 z.2
  have hgram : Matrix.gram ℂ f = Matrix.gram ℂ k := by
    ext a b
    exact (coordinateAction_inner v g hv M hM a.1 b.1 a.2 b.2).symm
  have he : Submodule.span ℂ (range f) = Submodule.span ℂ (range k) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨⟨⟨b,i⟩,a⟩, rfl⟩
      change v ⟨b,i⟩ a ∈ _
      rw [← coordinateAction_inverse v M hM b i a]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (mem_range_self (f := k) (Sigma.mk b j,a)))
    · rintro _ ⟨⟨⟨b,i⟩,a⟩, rfl⟩
      change coordinateAction v M ⟨b,i⟩ a ∈ _
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (mem_range_self (f := f) (Sigma.mk b j,a)))
  obtain ⟨U,hU,hfix⟩ := unitary_of_common_closed_span f k hgram (congrArg Submodule.topologicalClosure he)
  exact ⟨U, fun i a => hU (i,a), fun w hw => hfix w fun i => hw i.1 i.2⟩

end QG.Scalar.Records
