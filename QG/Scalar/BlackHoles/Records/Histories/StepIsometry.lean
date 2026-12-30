import QG.Scalar.BlackHoles.Records.Histories.Step

/-! The vacuum-input transition preserves the level pairing after summing over the output alphabet. -/

noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

private theorem unitary_sum_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M ∈ Matrix.unitaryGroup ι ℂ) (v w : ι → ℂ) :
    (∑ b, (∑ a, M b a * v a) * conj (∑ a, M b a * w a)) =
      ∑ a, v a * conj (w a) := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp hM
  have horth (a a' : ι) :
      (∑ b, M b a * conj (M b a')) = if a' = a then 1 else 0 := by
    have h := congrArg (fun A : Matrix ι ι ℂ => A a' a) hU
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, mul_comm] using h
  calc
    _ = ∑ b, ∑ a, ∑ a', (M b a * conj (M b a')) * (v a * conj (w a')) := by
      apply Finset.sum_congr rfl
      intro b _
      simp only [map_sum, map_mul]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      ring
    _ = ∑ a, ∑ a', ∑ b, (M b a * conj (M b a')) * (v a * conj (w a')) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ a', (if a' = a then (1 : ℂ) else 0) * (v a * conj (w a')) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [← Finset.sum_mul, horth]
    _ = _ := by simp [ite_mul]

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ}

/-- Summing the output-level pairings over the complete path alphabet
recovers the input-level pairing for each draw. -/
theorem stepVector_isometry (t : Schedule F d R s₀) (u : t.Port) (z : Draw t)
    (hR : 0 < R) {s : ℕ} (hs : s ≤ s₀) (v w : ℕ → ℂ) :
    (∑ k : Fin (s₀+1), levelPair d R (s-k.val*t.freq u)
      (stepVector t u z s k.val v) (stepVector t u z s k.val w)) =
      levelPair d R s v w := by
  let mixed (v : ℕ → ℂ) (b : Fin (D d R s)) :=
    ∑ a : Fin (D d R s), mixer t u z s b a * v a.val
  calc
    _ = ∑ b : Fin (D d R s), ∑ k : Fin (s₀+1),
        (‖contact t u s b.val 0 k.val‖^2 : ℝ) * mixed v b * conj (mixed w b) := by
      simp_rw [stepVector_pair t hR u z hs]
      exact Finset.sum_comm
    _ = ∑ b : Fin (D d R s), mixed v b * conj (mixed w b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
        vacuumColumn_sum t u hR hs, Complex.ofReal_one, one_mul]
    _ = levelPair d R s v w := by
      unfold levelPair
      rw [← Fin.sum_univ_eq_sum_range (fun a => v a * conj (w a))]
      exact unitary_sum_pair _ (mixer_unitary t u z s) _ _

end QG.Scalar.Records
