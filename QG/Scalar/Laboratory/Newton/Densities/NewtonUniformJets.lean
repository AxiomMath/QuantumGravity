import QG.Scalar.Laboratory.Newton.Densities.NewtonIncrementBounds
import QG.Scalar.Laboratory.Newton.Densities.NewtonIncrementJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonJets

/-! Simultaneous estimates for any fixed finite number of derivatives.
The smaller radius is independent of that number and of the degree. -/

noncomputable section

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real polarization on the larger ball supplies a smooth lift and
the same derivative price for all the finite sections. The dependence
on the uniform bound C is linear, including C = 0. -/
theorem newton_uniform_jets {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ M > (0:ℝ), ∀ {C : ℝ}, 0 ≤ C → ∀ {d : ℕ} (f : ℕ → E → F),
      (∀ n, ∃ p : MultilinearMap ℝ (fun _ : Fin (n+d) => E) F,
        newtonIncrement f n = fun x => p (fun _ => x)) →
      (∀ N x, ‖x‖ ≤ r → ‖f N x‖ ≤ C) →
      ∀ N x, ‖x‖ ≤ r/12 → NewtonJets k x (f N) (M*C) := by
  have hBr : 6/r * (r/12) < 1 := by field_simp; linarith
  have hB : 0 < 6/r := by positivity
  choose M hM jets using
    (fun i => newton_increment_jets (E := E) (F := F) hB (by positivity) hBr i)
  let S := ∑ i ∈ Finset.range (k+1), M i
  have hLe (i : ℕ) (hi : i ≤ k) : M i ≤ S :=
    Finset.single_le_sum (f := M) (fun n _ => (hM n).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hS := (hM 0).trans_le (hLe _ (Nat.zero_le _))
  refine ⟨S*2,by positivity,?_⟩
  intro C hC d f h hf N x hx
  have coeff := newton_increment_bound h hr hC hf
  have hc : NewtonIncrements d f := by
    intro n
    obtain ⟨p,hp,_⟩ := coeff n
    exact ⟨p,hp⟩
  refine ⟨AnalyticOnNhd.contDiff (fun z _ => hc.analyticAt N z),?_⟩
  intro i hi
  rw [mul_assoc]
  exact (jets i (by positivity : 0 ≤ 2*C) f coeff N x hx).trans
    (mul_le_mul_of_nonneg_right (hLe i hi) (by positivity))

/-- The same estimate for sequences initially supplied as continuous
multilinear diagonals. -/
theorem newton_continuous_jets {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ M > (0:ℝ), ∀ {C : ℝ}, 0 ≤ C → ∀ {d : ℕ} {f : ℕ → E → F},
      NewtonIncrements d f → (∀ N x, ‖x‖ ≤ r → ‖f N x‖ ≤ C) →
      ∀ N x, ‖x‖ ≤ r/12 → NewtonJets k x (f N) (M*C) := by
  obtain ⟨M,hM,jets⟩ := newton_uniform_jets (E := E) (F := F) hr k
  refine ⟨M,hM,?_⟩
  intro C hC d f h
  apply jets hC (d := d) f
  intro n
  obtain ⟨p,hp⟩ := h n
  exact ⟨p.toMultilinearMap,hp⟩

end QG.Scalar.Laboratory
