import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFrame

/-! Uniform approximation of operator families by high selected
output, with a single list before the operator and column are given. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {ι : Type} {V : Set Space3} {k n : ℕ} {X Y : ι → Op completedHilbert}

/-- Any prescribed accuracy is attained simultaneously, and is retained
after further enlargement of the selected span. -/
def NewtonHitUniform (V : Set Space3) (k : ℕ) (X : ι → Op completedHilbert) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ F in newtonHitFrames V, ∀ i, ‖(1-F.high k) * X i‖ ≤ ε

namespace NewtonHitUniform

theorem zero : NewtonHitUniform V k (fun _ : ι => 0) := by
  intro ε hε
  exact Eventually.of_forall fun _ _ => by rw [mul_zero, norm_zero]; exact hε.le

theorem add (hX : NewtonHitUniform V k X) (hY : NewtonHitUniform V k Y) :
    NewtonHitUniform V k (fun i => X i + Y i) := by
  intro ε hε
  filter_upwards [hX _ (half_pos hε),hY _ (half_pos hε)] with F hx hy i
  rw [mul_add]
  exact (norm_add_le _ _).trans ((add_le_add (hx i) (hy i)).trans_eq (add_halves _))

theorem sum {α : Type} (s : Finset α) (A : α → ι → Op completedHilbert)
    (h : ∀ a ∈ s, NewtonHitUniform V k (A a)) :
    NewtonHitUniform V k (fun i => ∑ a ∈ s, A a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem reindex {α : Type} (hX : NewtonHitUniform V k X) (f : α → ι) :
    NewtonHitUniform V k (fun i => X (f i)) := by
  intro ε hε
  filter_upwards [hX ε hε] with F h i
  exact h (f i)

theorem mul_right (hX : NewtonHitUniform V k X) {B : ℝ} (hB : 0 < B)
    (hY : ∀ i, ‖Y i‖ ≤ B) : NewtonHitUniform V k (fun i => X i * Y i) := by
  intro ε hε
  filter_upwards [hX (ε/B) (by positivity)] with F h i
  rw [← mul_assoc]
  exact (norm_mul_le _ _).trans
    ((mul_le_mul (h i) (hY i) (norm_nonneg _) (by positivity)).trans_eq
      (div_mul_cancel₀ ε hB.ne'))

theorem mul_const (hX : NewtonHitUniform V k X) (A : Op completedHilbert) :
    NewtonHitUniform V k (fun i => X i * A) :=
  hX.mul_right (B := ‖A‖+1) (by positivity) (fun _ => le_add_of_nonneg_right zero_le_one)

theorem smul (hX : NewtonHitUniform V k X) (z : ℂ) :
    NewtonHitUniform V k (fun i => z • X i) := by
  simpa only [mul_smul_comm, mul_one] using hX.mul_const (z • (1 : Op completedHilbert))

theorem sub (hX : NewtonHitUniform V k X) (hY : NewtonHitUniform V k Y) :
    NewtonHitUniform V k (fun i => X i - Y i) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hX.add (hY.smul (-1))

/-- Norm closure here is uniform in all spectator parameters. -/
theorem approx (h : ∀ ε > (0:ℝ), ∃ Y, NewtonHitUniform V k Y ∧ ∀ i, ‖X i - Y i‖ ≤ ε) :
    NewtonHitUniform V k X := by
  intro ε hε
  obtain ⟨Y,hY,close⟩ := h _ (half_pos hε)
  filter_upwards [hY _ (half_pos hε)] with F hF i
  let A := 1-F.high k
  have hA : ‖A‖ ≤ 1 := (F.selected k).project.one_sub.norm_le
  calc
    _ = ‖A * (X i - Y i) + A * Y i‖ := by rw [← mul_add,sub_add_cancel]
    _ ≤ ‖A * (X i - Y i)‖ + ‖A * Y i‖ := norm_add_le _ _
    _ ≤ ε/2 + ε/2 := add_le_add
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans (close i))) (hF i)
    _ = ε := add_halves _

/-- An approximable square with no total output through k also has
arbitrarily small output through k in the enlarging selected lists. -/
theorem square {A : Op completedHilbert} (hA : A ∈ newtonHitSpace V n)
    (hLow : newtonHitQ k * A = 0) : NewtonHitUniform V k (fun _ : ι => A) := by
  intro ε hε
  obtain ⟨B,hB,hClose⟩ := Metric.mem_closure_iff.mp
    (show A ∈ closure (newtonHitForms V n : Set (Op completedHilbert)) from hA) _ (half_pos hε)
  rw [dist_eq_norm] at hClose
  have bound (P : Op completedHilbert) (hP : ‖P‖ ≤ 1) : ‖P * A - P * B‖ ≤ ε/2 := by
    rw [← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans hClose.le)
  have hQ := bound (newtonHitQ k) (newtonHitQ_le k)
  rw [hLow,zero_sub,norm_neg] at hQ
  filter_upwards [newton_hit_frame_transfer k hB] with F hF _
  let P := 1 - F.high k
  have hP := bound P (F.selected k).project.one_sub.norm_le
  exact (norm_le_norm_sub_add (P*A) (P*B)).trans ((add_le_add hP (hF.trans hQ)).trans_eq (add_halves _))

end NewtonHitUniform

theorem NewtonHitSelected.uniform {R : Op completedHilbert} (hR : NewtonHitSelected V k R)
    (n : ℕ) : NewtonHitUniform V k (fun _ : ι => R * newtonHitQ n) := by
  intro ε hε
  filter_upwards [hR.refine n] with F hF _
  rw [hF,norm_zero]
  exact hε.le

end QG.Scalar.Laboratory
