import QG.ScalarModel.Information

/-! Bounds for the entropy of finite real vectors. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel
open scoped BigOperators

theorem add_entropyWeight_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x + entropyWeight x ≤ t - x * Real.log t := by
  rcases hx.eq_or_lt with hzero | hpos
  · simpa [← hzero, entropyWeight] using ht.le
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht hpos)) hx
    rw [Real.log_div ht.ne' hpos.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hpos.ne'] at h
    unfold entropyWeight
    linarith

private theorem entropyWeight_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    entropyWeight (x + y) ≤ entropyWeight x + entropyWeight y := by
  have log_mul_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      a * Real.log a ≤ a * Real.log b := by
    rcases ha.eq_or_lt with hzero | hpos
    · simp [← hzero]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hab) ha
  have hx' := log_mul_mono hx (le_add_of_nonneg_right hy)
  have hy' := log_mul_mono hy (le_add_of_nonneg_left hx)
  simp only [entropyWeight, neg_mul, add_mul]
  linarith

private theorem abs_entropyWeight_sub_of_le {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |entropyWeight a - entropyWeight b| ≤ |a - b| + entropyWeight |a - b| := by
  rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  have hgap : 0 ≤ b - a := sub_nonneg.mpr hab
  have hsub := entropyWeight_add_le ha hgap
  rw [show a + (b - a) = b by ring] at hsub
  have hnonneg : 0 ≤ entropyWeight (b - a) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hgap)
      (Real.log_nonpos hgap (by linarith))
  have hreverse : entropyWeight a - entropyWeight b ≤ b - a := by
    have hb0 := ha.trans hab
    rcases hb0.eq_or_lt with hzero | hpos
    · have ha0 : a = 0 := le_antisymm (hab.trans_eq hzero.symm) ha
      simp [ha0, ← hzero]
    · have ht := add_entropyWeight_le ha hpos
      have hlog := mul_nonpos_of_nonneg_of_nonpos hgap (Real.log_nonpos hb0 hb)
      unfold entropyWeight at ht ⊢
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_entropyWeight_sub_le {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |entropyWeight a - entropyWeight b| ≤ |a - b| + entropyWeight |a - b| := by
  rcases le_total a b with hab | hba
  · exact abs_entropyWeight_sub_of_le ha.1 hab hb.2
  · rw [abs_sub_comm (entropyWeight a) _, abs_sub_comm a b]
    exact abs_entropyWeight_sub_of_le hb.1 hba ha.2

private theorem sum_add_entropyWeight_le {ι : Type} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {t : ℝ} (ht : 0 < t) :
    (∑ i, (p i + entropyWeight (p i))) ≤ (Fintype.card ι : ℝ) * t - (∑ i, p i) * Real.log t := by
  calc
    (∑ i, (p i + entropyWeight (p i))) ≤ ∑ i, (t - p i * Real.log t) :=
      Finset.sum_le_sum fun i _ => add_entropyWeight_le (hp i) ht
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_mul]
      simp

/-- The entropy difference of two finite vectors in `[0,1]` with controlled `ℓ¹` distance. -/
theorem classicalEntropyContinuity {ι : Type} [Fintype ι] [Nonempty ι]
    (p q : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (he : 0 ≤ ε) (he1 : ε ≤ 1) (hd : ∑ i, |p i - q i| ≤ ε) :
    |(∑ i, entropyWeight (p i)) - ∑ i, entropyWeight (q i)| ≤
      ε * (2 + Real.log (Fintype.card ι) - Real.log ε) := by
  by_cases hzero : ε = 0
  · subst ε
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ |p i - q i| := fun i _ => abs_nonneg _
    have hsum : ∑ i, |p i - q i| = 0 := le_antisymm hd (Finset.sum_nonneg hnonneg)
    have hpq : p = q := by
      funext i
      exact sub_eq_zero.mp (abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)))
    simp [hpq]
  have hε : 0 < ε := lt_of_le_of_ne he (Ne.symm hzero)
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : 1 ≤ n := by
    dsimp [n]
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have ht : 0 < ε / n := div_pos hε hn
  have hlog : Real.log (ε / n) ≤ 0 :=
    Real.log_nonpos ht.le ((div_le_iff₀ hn).2 (by linarith))
  let d : ι → ℝ := fun i => |p i - q i|
  calc
    |(∑ i, entropyWeight (p i)) - ∑ i, entropyWeight (q i)| ≤
        ∑ i, (d i + entropyWeight (d i)) := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => abs_entropyWeight_sub_le (hp i) (hq i))
    _ ≤ n * (ε / n) - (∑ i, d i) * Real.log (ε / n) :=
      sum_add_entropyWeight_le d (fun _ => abs_nonneg _) ht
    _ ≤ ε - ε * Real.log (ε / n) := by
      rw [mul_div_cancel₀ _ hn.ne']
      exact sub_le_sub_left (mul_le_mul_of_nonpos_right hd hlog) ε
    _ ≤ ε * (2 + Real.log (Fintype.card ι) - Real.log ε) := by
      rw [Real.log_div hε.ne' hn.ne']
      dsimp [n]
      linarith

/-- A probability vector on a finite alphabet has entropy at most the log of its size. -/
theorem entropy_le_log_card {ι : Type} [Fintype ι] [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (∑ i, entropyWeight (p i)) ≤ Real.log (Fintype.card ι) := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := sum_add_entropyWeight_le p hp (inv_pos.mpr hn)
  rw [Finset.sum_add_distrib, hsum, mul_inv_cancel₀ hn.ne', one_mul, Real.log_inv] at h
  linarith

end QG.Scalar.Records
