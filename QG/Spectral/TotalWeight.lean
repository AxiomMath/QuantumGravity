import QG.Spectral.PowerComparison
import QG.Spectral.SparseShift

/-! Uniform comparison with the total number scale under a bounded additive
change of that weight on each matrix shift. -/

noncomputable section
open Filter
namespace QG.Spectral
open ScalarModel Recognition

variable {ι : Type} {H : Hilbert} {N k : ℕ} {c C L J M : ℝ}

/-- The threshold is chosen before the family of matrices, and the only
low-level input is the bound on d below that threshold in the a scale. -/
theorem uniformPowerRegularThrough (N k l : ℕ) (hc : 0 < c) (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    ∃ R : ℝ, ∀ {ι : Type} {T : ι → ι → ℂ} {d a : ι → ℝ} {L M : ℝ},
      CoerciveMatrix T d N c C L → (∀ i, 1 ≤ a i) → (∀ i, a i ≤ d i) →
      Tendsto a cofinite atTop → (∀ m n, T m n ≠ 0 → |a m - a n| ≤ J) →
      (∀ i, a i < R → d i ≤ M) → RegularThrough T d (a ^ l) c M k := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro ι T d a L M _ _ _ _ _ _ p hp hp'
    omega
  | succ k ih =>
    obtain ⟨R, hR⟩ := ih
    let e : ℝ := ((k + 1 : ℕ) : ℝ) - 1 / 2
    have he : 0 ≤ e := by unfold e; rw [Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨Q, hQ⟩ := sparseRatioThreshold N hc hC hJ (l * e) (by positivity)
    refine ⟨max R Q, ?_⟩
    intro ι T d a L M h ha had ht hs hm p hp hp'
    rcases Nat.eq_or_lt_of_le hp' with rfl | hlt
    · have hf : {i | ¬ Q ≤ a i}.Finite := eventually_cofinite.mp (ht.eventually_ge_atTop Q)
      refine ⟨hf.toFinset, ?_, ?_⟩
      · intro i hi
        exact hm i ((lt_of_not_ge (hf.mem_toFinset.mp hi)).trans_le (le_max_right R Q))
      · intro s n hn
        have hratio (i : ι) :
            ((a ^ l) i / (a ^ l) n) ^ e = (a i / a n) ^ ((l : ℝ) * e) := by
          rw [Pi.pow_apply, Pi.pow_apply, ← div_pow, Real.rpow_mul
            (div_nonneg (zero_le_one.trans (ha i)) (zero_le_one.trans (ha n))), Real.rpow_natCast]
        have hb := hQ T d a h.col h.entry ha had hs s n (by
          by_contra h'
          exact hn (hf.mem_toFinset.mpr h'))
        simp_rw [← hratio] at hb
        exact hb
    · exact hR h ha had ht hs (fun i hi => hm i (hi.trans_le (le_max_left _ _)))
        p hp (Nat.lt_succ_iff.mp hlt)

/-- The base-weight case of the uniform column threshold. -/
theorem uniformRegularThrough (N k : ℕ) (hc : 0 < c) (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    ∃ R : ℝ, ∀ {ι : Type} {T : ι → ι → ℂ} {d a : ι → ℝ} {L M : ℝ},
      CoerciveMatrix T d N c C L → (∀ i, 1 ≤ a i) → (∀ i, a i ≤ d i) →
      Tendsto a cofinite atTop → (∀ m n, T m n ≠ 0 → |a m - a n| ≤ J) →
      (∀ i, a i < R → d i ≤ M) → RegularThrough T d a c M k := by
  simpa only [pow_one] using uniformPowerRegularThrough N k 1 hc hC hJ

/-- Volume I · Total weight estimate, uniform through each prescribed order. -/
theorem totalWeightEstimate (N k : ℕ) (hc : 0 < c) (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    ∃ R : ℝ, ∀ {ι : Type} {H : Hilbert} {T : ι → ι → ℂ} {d a : ι → ℝ} {L M : ℝ}
      {b : HilbertBasis ι ℂ H.E} {S : Spectrum H},
      CoerciveMatrix T d N c C L → MatrixRealization S b T → (operatorScale S).nonnegative →
      (∀ i, 1 ≤ a i) → (∀ i, a i ≤ d i) → Tendsto a cofinite atTop →
      (∀ m n, T m n ≠ 0 → |a m - a n| ≤ J) → (∀ i, a i < R → d i ≤ M) →
      ∀ p : ℝ, 0 ≤ p → p ≤ k →
        PowerEstimate (operatorScale S) (weightSpectrum b a) p p
          (max 1 (lowerPowerConstant N c C L M k)) := by
  obtain ⟨R, hR⟩ := uniformRegularThrough N k hc hC hJ
  refine ⟨R, ?_⟩
  intro ι H T d a L M b S h hs h1 ha had ht hj hm p hp hk
  exact (h.lowerEstimate hs h1 ha had (hR h ha had ht hj hm)).below h1
    (weightNonnegative b a ha) hp hk

/-- A bounded additive change implies the ratio bound on the same shifts. -/
theorem ratioOfShift {a : ι → ℝ} (ha : ∀ i, 1 ≤ a i) (hJ : 0 ≤ J) {m n : ι}
    (h : |a m - a n| ≤ J) : a m ≤ (1 + J) * a n := by
  have hm := (le_abs_self _).trans h
  nlinarith only [hm, mul_le_mul_of_nonneg_left (ha n) hJ]

/-- In particular a polynomially bounded entry cost gives a reverse estimate
on the full higher domain of the number operator. -/
theorem SparseMatrix.polynomial {T : ι → ι → ℂ} {a : ι → ℝ}
    {b : HilbertBasis ι ℂ H.E} {S : Spectrum H} (h : SparseMatrix T N)
    (hs : MatrixColumns S.operator b T) (h1 : (operatorScale S).nonnegative)
    (ha : ∀ i, 1 ≤ a i) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    {r : ℝ} (hr : 0 ≤ r) (he : ∀ m n, ‖T m n‖ ≤ C * a n ^ r)
    (hj : ∀ m n, T m n ≠ 0 → |a m - a n| ≤ J) (k : ℕ) :
    PowerEstimate (weightSpectrum b a) (operatorScale S) (r * k) k
      (upperPowerConstant N C (1 + J) r k) := by
  intro v w hw
  obtain ⟨z, hz, hb⟩ := h.powers (multClosed S freqMeas) hs ha hC (by positivity) hr he
    (fun m n hmn => ratioOfShift ha hJ (hj m n hmn)) k hw
  exact ⟨z, (operatorScale_nat h1 k _ _).mpr hz, hb⟩

end QG.Spectral
