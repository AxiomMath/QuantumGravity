import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Consecutive Taylor masses on a fixed window. Their differences are
homogeneous even in the presence of the stage-dependent bias. -/

noncomputable section

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def newtonIncrement (f : ℕ → E → F) : ℕ → E → F
  | 0 => f 0
  | n+1 => f (n+1) - f n

/-- Degree d for the initial term and one additional slot for each
increment. Nothing is asserted about the norms of the coefficients. -/
def NewtonIncrements (d : ℕ) (f : ℕ → E → F) : Prop :=
  ∀ n : ℕ, ∃ p : ContinuousMultilinearMap ℝ (fun _ : Fin (n+d) => E) F,
    newtonIncrement f n = fun x => p (fun _ => x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem newton_increment_sum (f : ℕ → E → F) (N : ℕ) (x : E) :
    ∑ n ∈ Finset.range (N+1), newtonIncrement f n x = f N x := by
  induction N with
  | zero => simp [newtonIncrement]
  | succ n h =>
    rw [Finset.sum_range_succ, h, newtonIncrement, Pi.sub_apply, add_comm, sub_add_cancel]

theorem NewtonIncrements.analyticAt {d : ℕ} {f : ℕ → E → F} (h : NewtonIncrements d f)
    (N : ℕ) (x : E) : AnalyticAt ℝ (f N) x := by
  have hd (n : ℕ) : AnalyticAt ℝ (newtonIncrement f n) x := by
    obtain ⟨p,hp⟩ := h n
    rw [hp]
    exact p.analyticAt.comp
      ((ContinuousLinearMap.pi (fun _ : Fin (n+d) => ContinuousLinearMap.id ℝ E)).analyticAt x)
  induction N with
  | zero => exact hd 0
  | succ n h =>
    have he : newtonIncrement f (n+1) + f n = f (n+1) := sub_add_cancel _ _
    rw [← he]
    exact (hd (n+1)).add h

theorem newton_increments_constant {d : ℕ} {f : E → F}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin d => E) F)
    (hp : f = fun x => p (fun _ => x)) : NewtonIncrements d (fun _ => f) := by
  rintro (_ | n)
  · rw [zero_add]
    exact ⟨p,hp⟩
  · exact ⟨0, sub_self _⟩

end QG.Scalar.Laboratory
