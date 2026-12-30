import QG.Oscillator.EntryBounds
import QG.Spectral.PowerComparison

/-! Uniform absorption of small entries into the coercive and graph estimates. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Oscillator
open Spectral

private theorem sum_le_shift_width {n w : ℕ} {j : Occupation n}
    (s : Finset (Occupation n)) (f : Occupation n → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hshift : ∀ i, f i ≠ 0 → Shift w i j) (hbound : ∀ i, f i ≤ A) :
    (∑ i ∈ s, f i) ≤ (((2 * w + 1) ^ n : ℕ) : ℝ) * A := by
  obtain ⟨t, ht, hcover⟩ := shift_cover j w
  have he : (∑ i ∈ s ∩ t, f i) = ∑ i ∈ s, f i := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hnot
    by_contra hf
    exact hnot (Finset.mem_inter.mpr ⟨hi, hcover i (hshift i hf)⟩)
  have hcard : (s ∩ t).card ≤ (2 * w + 1) ^ n :=
    (Finset.card_le_card Finset.inter_subset_right).trans ht
  rw [← he]
  calc
    _ ≤ ∑ _ ∈ s ∩ t, A := Finset.sum_le_sum fun i _ => hbound i
    _ = ((s ∩ t).card : ℝ) * A := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hA

/-- A small entry bound in each column absorbs the Hermitian perturbation
into half of the diagonal form. -/
theorem finiteMatrixForm_absorb (n w : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : Occupation n → ℝ), (∀ j, 0 ≤ g j) →
      ∀ (E : Entries n), (∀ i j, conj (E i j) = E j i) →
      (∀ i j, E i j ≠ 0 → Shift w i j) → (∀ i j, ‖E i j‖ ≤ δ * g j) →
      ∀ (s : Finset (Occupation n)) (u : Occupation n → ℂ),
        |(finiteMatrixForm s E u u).re| ≤ (1 / 2 : ℝ) * ∑ j ∈ s, g j * ‖u j‖ ^ 2 := by
  let N : ℕ := (2 * w + 1) ^ n
  have hN : 0 < (N : ℝ) := by dsimp only [N]; positivity
  let δ := 1 / (2 * (N : ℝ))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, fun g hg E hE hshift hbound s u => ?_⟩
  have hcol (j : Occupation n) : (∑ i ∈ s, ‖E i j‖) ≤ (1 / 2 : ℝ) * g j := by
    have h := sum_le_shift_width (j := j) (w := w) s (fun i => ‖E i j‖) (mul_nonneg hδ.le (hg j))
      (fun i hi => hshift i j (norm_ne_zero_iff.mp hi)) (fun i => hbound i j)
    refine h.trans_eq ?_
    change (N : ℝ) * (δ * g j) = _
    dsimp only [δ]
    field_simp [hN.ne']
  have hsymm (i j : Occupation n) : ‖E i j‖ = ‖E j i‖ := by
    rw [← hE i j, Complex.norm_conj]
  have hswap : (∑ i ∈ s, ∑ j ∈ s, ‖u i‖ ^ 2 * ‖E i j‖) =
      ∑ i ∈ s, ∑ j ∈ s, ‖u j‖ ^ 2 * ‖E i j‖ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsymm i j]
  have hsum : (∑ i ∈ s, ∑ j ∈ s, ((‖u i‖ ^ 2 + ‖u j‖ ^ 2) / 2) * ‖E i j‖) =
      ∑ j ∈ s, ‖u j‖ ^ 2 * ∑ i ∈ s, ‖E i j‖ := by
    calc
      _ = (1 / 2 : ℝ) * ((∑ i ∈ s, ∑ j ∈ s, ‖u i‖ ^ 2 * ‖E i j‖) +
          (∑ i ∈ s, ∑ j ∈ s, ‖u j‖ ^ 2 * ‖E i j‖)) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i ∈ s, ∑ j ∈ s, ‖u j‖ ^ 2 * ‖E i j‖ := by rw [hswap]; ring
      _ = _ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  calc
    _ ≤ ‖finiteMatrixForm s E u u‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖conj (u i) * E i j * u j‖ := by
      unfold finiteMatrixForm
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((‖u i‖ ^ 2 + ‖u j‖ ^ 2) / 2) * ‖E i j‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_mul, Complex.norm_conj, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖u i‖ - ‖u j‖)]) (norm_nonneg _)
    _ = _ := hsum
    _ ≤ ∑ j ∈ s, ‖u j‖ ^ 2 * ((1 / 2 : ℝ) * g j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _)
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

/-- Small off-diagonal entries beyond the low band give the column
regularity bounds simultaneously through the specified order. -/
theorem regularThrough_of_small_entries (n r w h : ℕ) {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : Occupation n → ℝ), (∀ j, 1 ≤ d j) → LogSteps d L →
      ∀ (M : ℝ), (∀ j, level j ≤ r → d j ≤ M) → ∀ (T : Entries n),
      (∀ i j, T i j ≠ 0 → Shift w i j) →
      (∀ i j, i ≠ j → r < level j → ‖T i j‖ ≤ δ * d j) →
      RegularThrough T d d c M h := by
  let N : ℕ := (2 * w + 1) ^ n
  have hN : 0 < (N : ℝ) := by dsimp only [N]; positivity
  let J := Real.exp (2 * (w : ℝ) * L)
  have hJ : 1 ≤ J := Real.one_le_exp_iff.mpr (by positivity)
  let R := J ^ (h : ℝ) + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos
    (Real.rpow_nonneg (zero_le_one.trans hJ) _) zero_lt_one
  let δ := c / (2 * (N : ℝ) * R ^ 2)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, fun d hd hlog M hM T hshift hbound p hp hp' => ?_⟩
  refine ⟨lowBand n r, fun j hj => hM j (mem_lowBand.mp hj), ?_⟩
  intro s j hj
  have hjr : r < level j := lt_of_not_ge fun hr => hj (mem_lowBand.mpr hr)
  have hdpos (i : Occupation n) : 0 < d i := zero_lt_one.trans_le (hd i)
  let q := (p : ℝ) - 1 / 2
  have hq : 0 ≤ q := by
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
    dsimp only [q]
    linarith
  have hqh : q ≤ (h : ℝ) := by
    have hp₂ : (p : ℝ) ≤ h := by exact_mod_cast hp'
    dsimp only [q]
    linarith
  let f (i : Occupation n) := ‖T i j‖ / d j * ((d i / d j) ^ q - 1) ^ 2
  change (∑ i ∈ s, f i) ≤ c / 2
  have hfs (i : Occupation n) (hi : f i ≠ 0) : Shift w i j := by
    apply hshift i j
    intro hz
    exact hi (by simp [f, hz])
  have hf (i : Occupation n) : f i ≤ δ * R ^ 2 := by
    by_cases hz : T i j = 0
    · simpa [f, hz] using mul_nonneg hδ.le (sq_nonneg R)
    by_cases heq : i = j
    · subst i
      simpa [f, (hdpos j).ne'] using mul_nonneg hδ.le (sq_nonneg R)
    have hr : d i / d j ≤ J :=
      (div_le_iff₀ (hdpos j)).mpr ((hshift i j hz).ratio hd hlog hL)
    have hn0 : 0 ≤ d i / d j := div_nonneg (hdpos i).le (hdpos j).le
    have hpow : (d i / d j) ^ q ≤ J ^ (h : ℝ) :=
      (Real.rpow_le_rpow hn0 hr hq).trans (Real.rpow_le_rpow_of_exponent_le hJ hqh)
    have hpow0 : 0 ≤ (d i / d j) ^ q := Real.rpow_nonneg hn0 _
    have hsq : ((d i / d j) ^ q - 1) ^ 2 ≤ R ^ 2 := by
      have h : |(d i / d j) ^ q - 1| ≤ R := by
        exact abs_le.mpr ⟨by dsimp only [R]; linarith [Real.rpow_nonneg (zero_le_one.trans hJ) (h : ℝ)],
          by dsimp only [R]; linarith⟩
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    exact mul_le_mul ((div_le_iff₀ (hdpos j)).mpr (hbound i j heq hjr)) hsq
      (sq_nonneg _) hδ.le
  refine (sum_le_shift_width s f (mul_nonneg hδ.le (sq_nonneg _)) hfs hf).trans_eq ?_
  change (N : ℝ) * (δ * R ^ 2) = _
  dsimp only [δ]
  field_simp [hN.ne', hR.ne']

end QG.Oscillator
