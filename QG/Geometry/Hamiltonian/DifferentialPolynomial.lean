import QG.Geometry.Hamiltonian.TensorL2
import QG.Geometry.Constraints.Momentum

/-! Local homogeneous differential polynomials with their real spatial
adjoints. The slots keep all ordered spatial derivatives. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel

structure DifferentialSlot where
  op : TensorTest →ₗ[ℝ] Test
  adjoint (g : Test) : ∃ A : TensorTest, ∀ h : TensorTest,
    ⟪scalarL2 (op h), scalarL2 g⟫_ℝ = ⟪tensorL2 A, tensorL2 h⟫_ℝ

namespace DifferentialSlot

def entry (i j : Axis) : DifferentialSlot where
  op := { toFun := fun h => h i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  adjoint g := by
    refine ⟨fun k l => if k = i ∧ l = j then g else 0, fun h => ?_⟩
    rw [real_inner_comm]
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have he (k l : Axis) : ⟪scalarL2 (if k = i ∧ l = j then g else 0), scalarL2 (h k l)⟫_ℝ =
        if k = i ∧ l = j then ⟪scalarL2 g, scalarL2 (h k l)⟫_ℝ else 0 := by
      split <;> simp
    simp only [tensorL2_apply, he]
    simp [ite_and]

def diff (A : DifferentialSlot) (i : Axis) : DifferentialSlot where
  op := (testD i).toLinearMap.comp A.op
  adjoint g := by
    obtain ⟨B, hb⟩ := A.adjoint (testD i g)
    refine ⟨-B, fun h => ?_⟩
    change ⟪scalarL2 (testD i (A.op h)), scalarL2 g⟫_ℝ = _
    rw [map_neg, inner_neg_left, ← hb, testL2_ibp, neg_neg]

def word (l : List DifferentialSlot) (q : TensorTest) (x : Space3) :=
  (l.map fun a => a.op q x).prod

theorem cons (a : DifferentialSlot) (l : List DifferentialSlot) (q : TensorTest) :
    word (a :: l) q = fun x => a.op q x * word l q x := rfl

theorem differentiable (l : List DifferentialSlot) (q : TensorTest) :
    Differentiable ℝ (word l q) := by
  induction l with
  | nil => exact differentiable_const _
  | cons a l ih => exact (a.op q).differentiable.mul ih

end DifferentialSlot

inductive DifferentialPoly : ℕ → (TensorTest → Function3) → Prop
  | word (l : List DifferentialSlot) : DifferentialPoly l.length (DifferentialSlot.word l)
  | zero (n : ℕ) : DifferentialPoly n (fun _ _ => 0)
  | add {n F G} : DifferentialPoly n F → DifferentialPoly n G →
      DifferentialPoly n (fun q x => F q x + G q x)
  | scale {n F} (r : ℝ) : DifferentialPoly n F → DifferentialPoly n (fun q x => r * F q x)

namespace DifferentialPoly

variable {n m : ℕ} {F G : TensorTest → Function3}

theorem const (a : ℝ) : DifferentialPoly 0 (fun _ _ => a) := by
  simpa [DifferentialSlot.word] using scale a (word [])

theorem slot (A : DifferentialSlot) : DifferentialPoly 1 (fun q => A.op q) := by
  have he : DifferentialSlot.word [A] = fun q => ⇑(A.op q) := by
    funext q x
    simp [DifferentialSlot.word]
  rw [← he]
  exact word [A]

theorem entry (i j : Axis) : DifferentialPoly 1 (fun q => q i j) :=
  slot (DifferentialSlot.entry i j)

theorem sub (hf : DifferentialPoly n F) (hg : DifferentialPoly n G) :
    DifferentialPoly n (fun q x => F q x - G q x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (scale (-1) hg)

theorem div (hf : DifferentialPoly n F) (a : ℝ) :
    DifferentialPoly n (fun q x => F q x / a) := by
  simpa only [div_eq_mul_inv, mul_comm a⁻¹] using scale a⁻¹ hf

private theorem word_mul (l : List DifferentialSlot) (hg : DifferentialPoly m G) :
    DifferentialPoly (l.length + m) (fun q x => DifferentialSlot.word l q x * G q x) := by
  induction hg with
  | word w =>
    have h := word (l ++ w)
    rw [List.length_append] at h
    convert h using 1
    funext q x
    simp only [DifferentialSlot.word, List.map_append, List.prod_append]
  | zero => simp only [mul_zero]; exact zero _
  | add _ _ ih ik => simp only [mul_add]; exact ih.add ik
  | scale r _ ih => simp only [mul_left_comm _ r]; exact scale _ ih

theorem mul (hf : DifferentialPoly n F) (hg : DifferentialPoly m G) :
    DifferentialPoly (n + m) (fun q x => F q x * G q x) := by
  induction hf with
  | word w => exact word_mul w hg
  | zero => simp only [zero_mul]; exact zero _
  | add _ _ ih ik => simp only [add_mul]; exact ih.add ik
  | scale r _ ih => simp only [mul_assoc]; exact scale _ ih

theorem mul_degree {d : ℕ} (hf : DifferentialPoly n F) (hg : DifferentialPoly m G)
    (h : n + m = d) : DifferentialPoly d (fun q x => F q x * G q x) :=
  h ▸ hf.mul hg

theorem sum {ι : Type*} (a : Finset ι) {f : ι → TensorTest → Function3}
    (h : ∀ i ∈ a, DifferentialPoly n (f i)) :
    DifferentialPoly n (fun q x => ∑ i ∈ a, f i q x) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _
  | @insert i a hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem differentiable (hf : DifferentialPoly n F) (q : TensorTest) :
    Differentiable ℝ (F q) := by
  induction hf with
  | word l => exact DifferentialSlot.differentiable l q
  | zero => exact differentiable_const _
  | add _ _ ih ik => exact ih.add ik
  | scale r _ ih => exact ih.const_mul r

private theorem diff_word (l : List DifferentialSlot) (i : Axis) :
    DifferentialPoly l.length (fun q => partialD (DifferentialSlot.word l q) i) := by
  induction l with
  | nil =>
    have he : (fun q => partialD (DifferentialSlot.word [] q) i) = fun _ _ => 0 := by
      funext q x
      change partialD (fun _ => 1) i x = 0
      simp [partialD]
    rw [he]
    exact zero _
  | cons a l ih =>
    have he (q : TensorTest) (x : Space3) :
        partialD (DifferentialSlot.word (a :: l) q) i x =
          a.op q x * partialD (DifferentialSlot.word l q) i x +
            DifferentialSlot.word l q x * (a.diff i).op q x := by
      rw [DifferentialSlot.cons]
      exact partialD_mul (a.op q |>.differentiable x) (DifferentialSlot.differentiable l q x) i
    simp only [funext fun q => funext (he q)]
    exact ((slot a).mul_degree ih (by simp [Nat.add_comm])).add ((word l).mul (slot (a.diff i)))

theorem diff (hf : DifferentialPoly n F) (i : Axis) :
    DifferentialPoly n (fun q => partialD (F q) i) := by
  induction hf with
  | word l => exact diff_word l i
  | zero =>
    have he : partialD (fun _ => 0) i = fun _ => 0 := by funext x; simp [partialD]
    simp_rw [he]
    exact zero _
  | @add n F G hF hG ih ik =>
    have he (q : TensorTest) : partialD (fun x => F q x + G q x) i =
        fun x => partialD (F q) i x + partialD (G q) i x := by
      funext x
      rw [partialD, fderiv_fun_add (hF.differentiable q x) (hG.differentiable q x), add_apply]
      rfl
    simp_rw [he]
    exact ih.add ik
  | scale r _ ih =>
    simp_rw [partialD_scale]
    exact scale r ih

end DifferentialPoly

end QG.Geometry
