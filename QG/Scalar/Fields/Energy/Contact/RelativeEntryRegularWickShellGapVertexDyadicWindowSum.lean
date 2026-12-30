import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicFiniteWindow

/-! The quantitative finite-support cut gives a polynomial applied sum on each energy window. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

/-- A polynomial bound on the clipped operators suffices for a polynomial
sum on the energy window. The only summands used are the finitely many
below the explicit dyadic radius cutoff and the common initial segment. -/
theorem wickVertexDyadic_windowSum {H : Hilbert} (E : Spectrum H)
    {ħ : ℝ} (hħ : 0 < ħ) (d : ℕ) (J : ℕ → ℝ) (T : ℝ → ℕ → Op H)
    {K : ℝ} (hK : 0 ≤ K) (q p : ℕ) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let m (n : ℕ) := ⌊(r n)^2 * (J n)^(-1/8 : ℝ)⌋₊
    let e (n : ℕ) := ħ/(24*r n*ℓ n)
    (∀ n, 3 ≤ J n ∧ J n ≤ 1 + Real.log (1+r n)) →
    (∀ D n, 0 ≤ D → (T D n).comp (E.P (Iio (e n*((m n : ℝ)+1)))) = 0) →
    (∀ D n, 0 ≤ D → (T D n).comp (E.P (Iic D)) = T D n) →
    (∀ D n, 0 ≤ D → ‖T D n‖ ≤ K * (1+r n)^q * (1+D)^p) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, 0 ≤ D → ∃ U : Op H,
      HasSum (T D) U ∧ ‖U‖ ≤ C * (1+D)^(2*q+p+2) := by
  intro r ℓ m e hJ hFloor hClip hNorm
  have hrPow : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hr : Tendsto r atTop atTop :=
    hrPow.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n d) tendsto_id)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hr.eventually (wickVertexDyadic_firstFloor_late hħ))
  let A : ℝ := 1 + r n₀
  refine ⟨((n₀ : ℝ)+2) * K * A^q, by unfold A r; positivity, ?_⟩
  intro D hD
  let X := T D
  have hLate (n : ℕ) (hn : n₀ ≤ n) (hRad : D^2 < r n) : X n = 0 := by
    have hFirst := hn₀ n hn (J n) (hJ n).1 (hJ n).2
    have hℓ : 0 < ℓ n := by
      unfold ℓ wickVertexDyadicStageLength
      have hLog : 0 ≤ Real.log (J n) := Real.log_nonneg (by linarith [(hJ n).1])
      have hLogLog : 0 ≤ Real.log (1 + Real.log (J n)) := Real.log_nonneg (by linarith)
      linarith
    have hCount := (wickVertexDyadic_countFloors (j := J n) hħ.le (show 0 < r n by unfold r; positivity) hℓ).1
    have hRad' : D < Real.sqrt (r n) := (Real.lt_sqrt hD).2 hRad
    have hZero := wickVertexDyadic_zero_energy_window E (T D n)
      (hRad'.trans_le (hFirst.trans hCount)) (hFloor D n hD)
    exact (hClip D n hD).symm.trans hZero
  let b := n₀ + ⌈D^2⌉₊ + 1
  have hPow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hOne : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
      rw [Nat.cast_succ, pow_succ]
      linarith
  have hR (n : ℕ) : (n : ℝ) + 1 ≤ r n :=
    (hPow n).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left n d))
  have hZero (n : ℕ) (hn : n ∉ Finset.range b) : X n = 0 := by
    have hb : b ≤ n := by rwa [Finset.mem_range, not_lt] at hn
    have hn₀ : n₀ ≤ n := by unfold b at hb; omega
    have hCeil : ⌈D^2⌉₊ ≤ n := by unfold b at hb; omega
    have hCeil' : D^2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hCeil)
    exact hLate n hn₀ (lt_of_lt_of_le (by linarith) (hR n))
  let U := ∑ n ∈ Finset.range b, X n
  have hSum : HasSum X U := hasSum_sum_of_ne_finset_zero hZero
  refine ⟨U, hSum, ?_⟩
  · have hRadius (n : ℕ) (hn : X n ≠ 0) : 1 + r n ≤ A * (1+D)^2 := by
      by_cases hI : n < n₀
      · have hle : r n ≤ r n₀ := pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hI.le d)
        have hA : 0 ≤ A := by unfold A r; positivity
        have hD₁ : 1 ≤ (1+D)^2 := one_le_pow₀ (by linarith)
        exact (add_le_add_right hle 1).trans (le_mul_of_one_le_right hA hD₁)
      · have hle : r n ≤ D^2 := not_lt.mp fun h => hn (hLate n (not_lt.mp hI) h)
        have hA : 1 ≤ A := by
          have hR₀ : 0 ≤ r n₀ := by unfold r; positivity
          unfold A
          linarith
        exact (add_le_add_right hle 1).trans ((show 1+D^2 ≤ (1+D)^2 by nlinarith).trans
          (le_mul_of_one_le_left (sq_nonneg _) hA))
    have hEach (n : ℕ) : ‖X n‖ ≤ K * A^q * (1+D)^(2*q+p) := by
      by_cases hz : X n = 0
      · rw [hz, norm_zero]
        unfold A r
        positivity
      · refine (hNorm D n hD).trans ?_
        calc
          _ ≤ K * (A*(1+D)^2)^q * (1+D)^p := by gcongr; exact hRadius n hz
          _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
    have hB : (b : ℝ) ≤ ((n₀ : ℝ)+2) * (1+D)^2 := by
      have hCeil : (⌈D^2⌉₊ : ℝ) < D^2 + 1 := Nat.ceil_lt_add_one (sq_nonneg D)
      have hD₁ : 1 ≤ (1+D)^2 := one_le_pow₀ (by linarith)
      have hSq : D^2 ≤ (1+D)^2 - 1 := by nlinarith
      have hN : (n₀ : ℝ) ≤ (n₀ : ℝ) * (1+D)^2 :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hD₁
      unfold b
      push_cast
      nlinarith
    calc
      ‖U‖ ≤ ∑ n ∈ Finset.range b, ‖X n‖ := norm_sum_le _ _
      _ ≤ (b : ℝ) * (K * A^q * (1+D)^(2*q+p)) := by
        simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
          Finset.sum_le_sum (fun n (_ : n ∈ Finset.range b) => hEach n)
      _ ≤ ((n₀ : ℝ)+2) * (1+D)^2 * (K * A^q * (1+D)^(2*q+p)) := by
        refine mul_le_mul_of_nonneg_right hB ?_
        unfold A r
        positivity
      _ = _ := by rw [pow_add]; ring

end QG.Scalar.Fields
