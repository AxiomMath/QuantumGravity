import QG.Geometry.Constraints.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Vanishing order on lines, followed by polarization on arbitrary
tuples. The leading coefficient at the specified degree may itself vanish. -/

noncomputable section
namespace QG.Geometry

structure Leading (n : ℕ) (f : ℝ → ℝ) (a : ℝ) : Prop where
  analytic : AnalyticAt ℝ f 0
  below (k : ℕ) : k < n → iteratedDeriv k f 0 = 0
  at_degree : iteratedDeriv n f 0 = (n.factorial : ℝ) * a

variable {n m : ℕ} {f g : ℝ → ℝ} {a b : ℝ}

theorem Leading.constant_term (h : AnalyticAt ℝ f 0) : Leading 0 f (f 0) :=
  ⟨h, by simp, by simp⟩

theorem Leading.linear_term (h : AnalyticAt ℝ f 0) (h0 : f 0 = 0) :
    Leading 1 f (deriv f 0) := by
  refine ⟨h, fun k hk => ?_, by simp⟩
  rw [show k = 0 by omega, iteratedDeriv_zero]
  exact h0

theorem Leading.sum {ι : Type*} {u : ι → ℝ → ℝ} {c : ι → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, Leading n (u i) (c i)) :
    Leading n (fun t => ∑ i ∈ s, u i t) (∑ i ∈ s, c i) := by
  have ha := fun i hi => (h i hi).analytic
  refine ⟨s.analyticAt_fun_sum ha, fun k hk => ?_, ?_⟩
  · rw [iteratedDeriv_fun_sum (fun i hi => (ha i hi).contDiffAt)]
    exact Finset.sum_eq_zero fun i hi => (h i hi).below _ hk
  · rw [iteratedDeriv_fun_sum (fun i hi => (ha i hi).contDiffAt), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).at_degree

theorem Leading.mul (hf : Leading n f a) (hg : Leading m g b) :
    Leading (n+m) (fun t => f t * g t) (a*b) := by
  refine ⟨hf.analytic.fun_mul hg.analytic, fun k hk => ?_, ?_⟩
  · rw [iteratedDeriv_fun_mul hf.analytic.contDiffAt hg.analytic.contDiffAt]
    apply Finset.sum_eq_zero
    intro i hi'
    have := Finset.mem_range.mp hi'
    by_cases hi : i < n
    · rw [hf.below i hi, mul_zero, zero_mul]
    · rw [hg.below _ (by omega), mul_zero]
  rw [iteratedDeriv_fun_mul hf.analytic.contDiffAt hg.analytic.contDiffAt,
    Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
  · have hc : ((n+m).choose n : ℝ) * n.factorial * m.factorial = (n+m).factorial := by
      have ht := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n m)
      rw [Nat.add_sub_cancel_left] at ht
      exact_mod_cast ht
    rw [Nat.add_sub_cancel_left, hf.at_degree, hg.at_degree, ← hc]
    ring
  · intro i hi hne
    have := Finset.mem_range.mp hi
    rcases hne.lt_or_gt with h | h
    · rw [hf.below _ h, mul_zero, zero_mul]
    · rw [hg.below _ (by omega), mul_zero]

theorem Leading.prod {ι : Type*} {u : ι → ℝ → ℝ} {c : ι → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, Leading 1 (u i) (c i)) :
    Leading s.card (fun t => ∏ i ∈ s, u i t) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty, Finset.prod_empty]; exact constant_term analyticAt_const
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.add_comm]
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ}

theorem analytic_ray (ha : AnalyticAt ℝ u 0) (z : E) :
    AnalyticAt ℝ (fun t : ℝ => u (t • z)) 0 := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ z
  have h : AnalyticAt ℝ u (L 0) := by rwa [map_zero]
  exact h.comp (L.analyticAt _)

theorem ray_deriv (ha : AnalyticAt ℝ u 0) (z : E) :
    deriv (fun t : ℝ => u (t • z)) 0 = fderiv ℝ u 0 z := by
  simpa using iteratedDeriv_ray ha z 1

/-- Diagonal comparison determines the full symmetric derivative, even
if the chosen representation A of the diagonal is asymmetric. -/
theorem polarize (ha : AnalyticAt ℝ u 0) (A : E [×n]→L[ℝ] ℝ)
    (h : ∀ z, iteratedDeriv n (fun t : ℝ => u (t • z)) 0 =
      (n.factorial : ℝ) * A (fun _ => z)) (v : Fin n → E) :
    iteratedFDeriv ℝ n u 0 v = ∑ σ : Equiv.Perm (Fin n), A (fun i => v (σ i)) := by
  obtain ⟨p, r, hp⟩ := ha
  have hdiag : (fun z => p n (fun _ => z)) = fun z => A (fun _ => z) := by
    funext z
    have he := h z
    rw [iteratedDeriv_ray ⟨p, r, hp⟩, ← hp.factorial_smul, nsmul_eq_mul] at he
    exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) he
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace, ← (p n).iteratedFDeriv_comp_diagonal (0 : E),
    hdiag, A.iteratedFDeriv_comp_diagonal]

theorem mixed_zero (ha : AnalyticAt ℝ u 0)
    (h : ∀ z, iteratedDeriv n (fun t : ℝ => u (t • z)) 0 = 0) :
    iteratedFDeriv ℝ n u 0 = 0 := by
  ext v
  rw [polarize ha (0 : E [×n]→L[ℝ] ℝ) (by simp [h])]
  simp

end QG.Geometry
