import QG.Scalar.Laboratory.Newton.Probes.NewtonHitUniform
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitRow

/-! Simultaneous selected occupation estimates on bounded finite-count
columns. Local rows may use up one selected leg. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {ι : Type} {V : Set Space3} {n m k l : ℕ} {X Y : ι → Op completedHilbert}

/-- Uniformity and boundedness are over every parameter of the family.
The count condition is on the output, with no restriction on the input. -/
structure NewtonHitColumns (V : Set Space3) (n k : ℕ) (X : ι → Op completedHilbert) : Prop where
  bounded : ∃ B > (0 : ℝ), ∀ i, ‖X i‖ ≤ B
  count : ∀ i, newtonHitQ n * X i = X i
  uniform : NewtonHitUniform V k X

theorem NewtonHitSelected.columns {R : Op completedHilbert} (hR : NewtonHitSelected V k R)
    (n : ℕ) : NewtonHitColumns V n k (fun _ : ι => R * newtonHitQ n) := by
  refine ⟨⟨1,one_pos,fun _ => (norm_mul_le _ _).trans ?_⟩,fun _ => ?_,hR.uniform n⟩
  · exact (mul_le_of_le_one_left (norm_nonneg _) hR.project.norm_le).trans (newtonHitQ_le _)
  · rw [← mul_assoc, ← (hR.count n).eq, mul_assoc, (newtonHitQ_mul (le_refl n)).1]

private theorem hit_lower_requirement {R : Op completedHilbert}
    (hR : NewtonHitSelected V (k+1) R) (n : ℕ) :
    NewtonHitUniform V k (fun _ : ι => R * newtonHitQ n) := by
  apply NewtonHitUniform.square ((newtonHitForms V n).le_topologicalClosure (hR.forms n))
  have low : newtonHitQ k * R = 0 := by
    rw [← (newtonHitQ_mul (Nat.le_succ k)).1, mul_assoc, hR.low, mul_zero]
  rw [← mul_assoc, low, zero_mul]

namespace NewtonHitColumns

theorem add (hX : NewtonHitColumns V n k X) (hY : NewtonHitColumns V n k Y) :
    NewtonHitColumns V n k (fun i => X i + Y i) := by
  obtain ⟨A,hA,bX⟩ := hX.bounded
  obtain ⟨B,hB,bY⟩ := hY.bounded
  exact ⟨⟨A+B,add_pos hA hB,fun i => (norm_add_le _ _).trans (add_le_add (bX i) (bY i))⟩,
    fun i => by rw [mul_add,hX.count,hY.count], hX.uniform.add hY.uniform⟩

theorem sub (hX : NewtonHitColumns V n k X) (hY : NewtonHitColumns V n k Y) :
    NewtonHitColumns V n k (fun i => X i - Y i) := by
  obtain ⟨A,hA,bX⟩ := hX.bounded
  obtain ⟨B,hB,bY⟩ := hY.bounded
  exact ⟨⟨A+B,add_pos hA hB,fun i => (norm_sub_le _ _).trans (add_le_add (bX i) (bY i))⟩,
    fun i => by rw [mul_sub,hX.count,hY.count], hX.uniform.sub hY.uniform⟩

theorem sum {α : Type} (s : Finset α) (A : α → ι → Op completedHilbert)
    (h : ∀ a ∈ s, NewtonHitColumns V n k (A a)) :
    NewtonHitColumns V n k (fun i => ∑ a ∈ s, A a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨1,one_pos,fun _ => by rw [norm_zero]; exact zero_le_one⟩,
      fun _ => mul_zero _, NewtonHitUniform.zero⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Test a bounded left multiplier on individual selected tails.
Its norm is used only to set a tolerance at this fixed count. -/
theorem left (hX : NewtonHitColumns V n k X) {B : ℝ} (hB : 0 < B)
    (bound : ∀ i, ‖Y i‖ ≤ B)
    (cut : ∀ i, newtonHitQ m * (Y i * newtonHitQ n) = Y i * newtonHitQ n)
    (high : ∀ R, NewtonHitSelected V k R →
      NewtonHitUniform V l (fun i => Y i * (R * newtonHitQ n))) :
    NewtonHitColumns V m l (fun i => Y i * X i) := by
  obtain ⟨A,hA,bX⟩ := hX.bounded
  refine ⟨⟨B*A,mul_pos hB hA,fun i => (norm_mul_le _ _).trans
    (mul_le_mul (bound i) (bX i) (norm_nonneg _) hB.le)⟩, ?_, ?_⟩
  · intro i
    have eq := congrArg (fun Z => Z * X i) (cut i)
    simpa only [mul_assoc, hX.count] using eq
  apply NewtonHitUniform.approx
  intro ε hε
  obtain ⟨F,hF⟩ := (hX.uniform _ (div_pos hε hB)).exists
  refine ⟨_,(high _ (F.selected k)).mul_right hA bX,?_⟩
  intro i
  calc
    _ = ‖Y i * ((1 - F.high k) * X i)‖ := by
      simp only [mul_assoc, hX.count, sub_mul, one_mul, mul_sub]
    _ ≤ B * (ε/B) := (norm_mul_le _ _).trans
      (mul_le_mul (bound i) (hF i) (norm_nonneg _) hB.le)
    _ = ε := mul_div_cancel₀ _ hB.ne'

theorem fixed (hX : NewtonHitColumns V n k X) (A : Op completedHilbert)
    (cut : newtonHitQ m * (A * newtonHitQ n) = A * newtonHitQ n)
    (high : ∀ R, NewtonHitSelected V k R →
      NewtonHitUniform V l (fun _ : ι => A * (R * newtonHitQ n))) :
    NewtonHitColumns V m l (fun i => A * X i) :=
  hX.left (Y := fun _ => A) (B := ‖A‖+1) (by positivity)
    (fun _ => le_add_of_nonneg_right zero_le_one) (fun _ => cut) high

theorem lower (hX : NewtonHitColumns V n (k+1) X) : NewtonHitColumns V n k X := by
  have high (R) (hR : NewtonHitSelected V (k+1) R) :
      NewtonHitUniform V k (fun _ : ι => 1 * (R * newtonHitQ n)) := by
    simp only [one_mul]
    exact hit_lower_requirement hR n
  simpa only [one_mul] using hX.fixed (m := n) 1
    (by rw [one_mul,(newtonHitQ_mul (le_refl n)).1]) high

/-- A single local row increases the total count by at most one and
can consume at most one unit of the selected occupation margin. -/
theorem row {c : Constants} {D : NewtonLocalGroup c} (hX : NewtonHitColumns V n (k+1) X)
    (h : NewtonHitContractions D V) (hn : k ≤ n) :
    NewtonHitColumns V (n+1) k (fun i => D.row n * X i) := by
  apply hX.fixed (D.row n) (newton_hit_stone D 0 n).2.1
  intro R hR
  obtain ⟨hSpace,hLow⟩ := newton_hit_shift h hR (Nat.succ_le_succ hn)
  simp only [newton_hit_row D hR n]
  exact ((hit_lower_requirement hR (n+1)).mul_const (D.row n * newtonHitQ n)).add
    ((NewtonHitUniform.square hSpace hLow).mul_const (newtonHitQ n))

end NewtonHitColumns

end QG.Scalar.Laboratory
