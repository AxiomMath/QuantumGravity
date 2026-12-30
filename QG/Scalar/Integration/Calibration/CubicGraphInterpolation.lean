import QG.Scalar.Integration.Calibration.ConjugatedEnergyPowers

/-! Discrete interpolation for fourth differences on an operator graph. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Recognition QG.Spectral

private def cubicCoefficients (x : ℝ) : Fin 4 → ℝ :=
  ![-((x - 1) * (x - 2) * (x - 3)) / 6,
    x * (x - 2) * (x - 3) / 2,
    -(x * (x - 1) * (x - 3)) / 2,
    x * (x - 1) * (x - 2) / 6]

private theorem cubicCoefficients_rec (x : ℝ) (i : Fin 4) :
    cubicCoefficients (x + 4) i = 4 * cubicCoefficients (x + 3) i -
      6 * cubicCoefficients (x + 2) i + 4 * cubicCoefficients (x + 1) i - cubicCoefficients x i := by
  fin_cases i <;> simp [cubicCoefficients] <;> ring

private theorem cubicCoefficients_bound {x : ℝ} (hx : 0 ≤ x) (i : Fin 4) :
    |cubicCoefficients x i| ≤ (x + 3) ^ 3 := by
  have h0 : |x| ≤ x + 3 := by rw [abs_of_nonneg hx]; linarith
  have h1 : |x-1| ≤ x + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |x-2| ≤ x + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 : |x-3| ≤ x + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hAux {a b c : ℝ} (ha : |a| ≤ x+3) (hb : |b| ≤ x+3) (hc : |c| ≤ x+3) :
      |a| * |b| * |c| ≤ (x+3)^3 := by
    rw [pow_succ, pow_two]
    gcongr
  fin_cases i <;> norm_num [cubicCoefficients, abs_div, abs_mul] <;>
    apply (div_le_self (by positivity) (by norm_num)).trans
  · exact hAux h1 h2 h3
  · exact hAux h0 h2 h3
  · exact hAux h0 h1 h3
  · exact hAux h0 h1 h2

private theorem cubicSequence_interpolate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : ℕ → E) (hF : ∀ n, F (n + 4) = (4 : ℝ) • F (n + 3) - (6 : ℝ) • F (n + 2) +
      (4 : ℝ) • F (n + 1) - F n) (n : ℕ) :
    F n = ∑ i : Fin 4, cubicCoefficients n i • F i := by
  let P (n : ℕ) := ∑ i : Fin 4, cubicCoefficients n i • F i
  have hP (n : ℕ) : P (n + 4) = (4 : ℝ) • P (n + 3) - (6 : ℝ) • P (n + 2) +
      (4 : ℝ) • P (n + 1) - P n := by
    simp only [P, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Finset.smul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, smul_smul, ← sub_smul, ← add_smul, cubicCoefficients_rec]
  have hSmall (i : Fin 4) : F i = P i := by
    fin_cases i <;> norm_num [P, Fin.sum_univ_succ, cubicCoefficients]
  change F n = P n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · exact hSmall ⟨n, hn⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
      rw [Nat.add_comm 4 k, hF, hP, ih (k+3) (by omega), ih (k+2) (by omega),
        ih (k+1) (by omega), ih k (by omega)]

/-- A zero fourth difference propagates bounds at four sites to an exact
spectral graph along the entire sequence, at cubic cost in the index. -/
theorem graphBound_of_cubicSequence {H : Hilbert} {A : Spectrum H} {p : ℝ}
    (F : ℕ → H.E) (hF : ∀ n, F (n + 4) = (4 : ℝ) • F (n + 3) - (6 : ℝ) • F (n + 2) +
      (4 : ℝ) • F (n + 1) - F n) {C : ℝ}
    (hGraph : ∀ i : Fin 4, A.graphBound p (F i) C) (n : ℕ) :
    A.graphBound p (F n) (4 * ((n : ℝ) + 3) ^ 3 * C) := by
  choose y hy hNorm using hGraph
  rw [cubicSequence_interpolate F hF n]
  refine ⟨∑ i : Fin 4, cubicCoefficients n i • y i, ?_, ?_⟩
  · apply graphMem.mpr
    convert (A.power p).graph.sum_mem (t := Finset.univ) fun i _ =>
      (A.power p).graph.smul_mem (cubicCoefficients n i : ℂ) (graphMem.mp (hy i)) using 1
    ext <;> simp [Fin.sum_univ_succ]
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 4, ((n : ℝ) + 3) ^ 3 * C := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (cubicCoefficients_bound (Nat.cast_nonneg _) i) (hNorm i)
          (norm_nonneg _) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]; ring

end QG.Scalar.Integration
