import QG.Scalar.Laboratory.Newton.Flow.NewtonWordGrowth

/-! Differentiating the finite sum of physical word energies. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- A uniform bound at order `m - 1` controls the absolute derivative of
the Sobolev energy by the square of the order-`m` norm. -/
theorem newton_sobolev_growth {m : ℕ} (hm : 6 ≤ m) {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) :
    ∃ C > (0 : ℝ), ∀ {f : E → ℝ} {r : ℝ}, NewtonInteraction f r D m →
      ∀ {ρ T : ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp}, solves ρ grad z y T →
      ∀ {t}, t ∈ Set.Icc (-T) T → ‖newtonPoint (y t)‖ ≤ r → xNorm (m - 1) (y t) ≤ R →
      X 2 (grad (y t)) → newtonPoint (grad (y t)) =
        newtonPoint (y t) + newtonGradient f (newtonPoint (y t)) →
      ∃ d, HasDerivAt (fun s => newtonSobolevEnergy f m (y s)) d t ∧
        |d| ≤ C * xNorm m (y t) ^ 2 := by
  classical
  obtain ⟨K, hK, hWord⟩ := newton_word_growth hm hD hR
  let count := ∑ n ∈ Finset.range (m + 1), (Fintype.card (Fin n → Axis) : ℝ)
  have hCount : 0 ≤ count := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(count + 1) * K, mul_pos (add_pos_of_nonneg_of_pos hCount zero_lt_one) hK, ?_⟩
  intro f r hF ρ T y z grad hSol t ht hBall hPrev hX hGrad
  let xSq := xNorm m (y t) ^ 2
  have hWordAt (n : ℕ) (hn : n ≤ m) (a : Fin n → Axis) :=
    hWord hF hSol ht hBall hPrev hX hGrad hn a
  let d (n : ℕ) (a : Fin n → Axis) : ℝ := if hn : n ≤ m then (hWordAt n hn a).choose else 0
  have hd (n : ℕ) (hn : n ∈ Finset.range (m + 1)) (a : Fin n → Axis) :
      HasDerivAt (fun s => newtonWordEnergy f a (y s)) (d n a) t ∧ |d n a| ≤ K * xSq := by
    have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    simpa only [d, dite_eq_left hn', xSq] using (hWordAt n hn' a).choose_spec
  refine ⟨∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Axis, d n a, ?_, ?_⟩
  · unfold newtonSobolevEnergy
    exact HasDerivAt.fun_sum fun n hn => HasDerivAt.fun_sum fun a _ => (hd n hn a).1
  · calc
      _ ≤ ∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Axis, |d n a| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
          fun n _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ n ∈ Finset.range (m + 1), ∑ _ : Fin n → Axis, K * xSq :=
        Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun a _ => (hd n hn a).2
      _ = count * (K * xSq) := by simp [count, Finset.sum_mul]
      _ ≤ _ := by
        change _ ≤ (count + 1) * K * xSq
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (mul_nonneg hK.le (sq_nonneg _))

end QG.Scalar.Laboratory
