import QG.Boson.WhiteSymbol

/-! Uniform pointwise bound on the whitened cubic on its momentum plane. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields
open QG.Boson ScalarModel WhiteSymbol
open private constantScale constantScale_pos legScale_eq sqrt_mul_radius_div from QG.Boson.WhiteSymbol.Scaling

/-- The length of the shortest leg of a cubic momentum triple. -/
def responseMinRadius (k : Shell 3) : ℝ := min ‖k 0‖ (min ‖k 1‖ ‖k 2‖)

private theorem le_responseMinRadius {k : Shell 3} {r : ℝ} :
    r ≤ responseMinRadius k ↔ ∀ j, r ≤ ‖k j‖ := by
  rw [responseMinRadius, le_min_iff, le_min_iff]
  constructor
  · intro h j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · exact fun h => ⟨h 0, h 1, h 2⟩

private theorem responseMinRadius_permute (k : Shell 3) (σ : Equiv.Perm (Fin 3)) :
    responseMinRadius (k ∘ σ) = responseMinRadius k := by
  apply le_antisymm
  · apply le_responseMinRadius.mpr
    intro i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (le_responseMinRadius (k := k ∘ σ)).mp le_rfl (σ.symm i)
  · exact le_responseMinRadius.mpr fun i => le_responseMinRadius.mp le_rfl (σ i)

private theorem mul_minRadius_le {a b d m : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hm : 0 ≤ m) (hmb : m ≤ b) (hmd : m ≤ d) (ha : a ≤ b + d) :
    a * m ≤ 2 * b * d := by
  calc
    a * m ≤ (b + d) * m := mul_le_mul_of_nonneg_right ha hm
    _ = b * m + d * m := add_mul _ _ _
    _ ≤ b * d + d * b := add_le_add (mul_le_mul_of_nonneg_left hmd hb)
      (mul_le_mul_of_nonneg_left hmb hd)
    _ = 2 * b * d := by ring

private theorem sqrt_radius_term {a b d m : ℝ} (ha : 0 ≤ a)
    (h : a * m ≤ 2 * b * d) :
    a * Real.sqrt m ≤ Real.sqrt (2 * a * b * d) := by
  have h' : a * a * m ≤ 2 * a * b * d := by
    calc
      _ = a * (a * m) := mul_assoc _ _ _
      _ ≤ a * (2 * b * d) := mul_le_mul_of_nonneg_left h ha
      _ = _ := by ring
  calc
    a * Real.sqrt m = Real.sqrt (a * a * m) := by
      rw [Real.sqrt_mul (mul_nonneg ha ha), Real.sqrt_mul_self ha]
    _ ≤ _ := Real.sqrt_le_sqrt h'

private theorem radius_ratio {k : Shell 3} (hplane : ∑ j, k j = 0)
    (hk : ∀ j, k j ≠ 0) :
    (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖) ≤
      3 * Real.sqrt 2 / Real.sqrt (responseMinRadius k) := by
  let a := ‖k 0‖
  let b := ‖k 1‖
  let d := ‖k 2‖
  let m := responseMinRadius k
  have ha : 0 < a := norm_pos_iff.mpr (hk 0)
  have hb : 0 < b := norm_pos_iff.mpr (hk 1)
  have hd : 0 < d := norm_pos_iff.mpr (hk 2)
  have hm : 0 < m := lt_min ha (lt_min hb hd)
  have hmj (j : Fin 3) : m ≤ ‖k j‖ := le_responseMinRadius.mp le_rfl j
  simp only [Fin.sum_univ_three] at hplane
  have h₀ : a ≤ b + d := by
    have e : k 0 = -(k 1 + k 2) := eq_neg_iff_add_eq_zero.mpr (by simpa [add_assoc] using hplane)
    dsimp [a, b, d]
    rw [e, norm_neg]
    exact norm_add_le _ _
  have h₁ : b ≤ a + d := by
    have e : k 1 = -(k 0 + k 2) := eq_neg_iff_add_eq_zero.mpr (by
      simpa [add_assoc, add_left_comm, add_comm] using hplane)
    dsimp [a, b, d]
    rw [e, norm_neg]
    exact norm_add_le _ _
  have h₂ : d ≤ a + b := by
    have e : k 2 = -(k 0 + k 1) := eq_neg_iff_add_eq_zero.mpr (by
      simpa [add_comm] using hplane)
    dsimp [a, b, d]
    rw [e, norm_neg]
    exact norm_add_le _ _
  have t₀ := sqrt_radius_term ha.le (mul_minRadius_le hb.le hd.le hm.le (hmj 1) (hmj 2) h₀)
  have t₁ := sqrt_radius_term hb.le (mul_minRadius_le ha.le hd.le hm.le (hmj 0) (hmj 2) h₁)
  have t₂ := sqrt_radius_term hd.le (mul_minRadius_le ha.le hb.le hm.le (hmj 0) (hmj 1) h₂)
  have e₁ : 2 * b * a * d = 2 * a * b * d := by ring
  have e₂ : 2 * d * a * b = 2 * a * b * d := by ring
  rw [e₁] at t₁
  rw [e₂] at t₂
  simp only [Fin.sum_univ_three, Fin.prod_univ_three]
  change (a + b + d) / Real.sqrt (a * b * d) ≤ 3 * Real.sqrt 2 / Real.sqrt m
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hm)).2
  rw [show 2 * a * b * d = 2 * (a * b * d) by ring, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    at t₀ t₁ t₂
  rw [add_mul, add_mul]
  linarith

/-- The actual whitening factors leave at most one inverse square root of
    the least radius, uniformly over all shear cutoffs. -/
theorem response_scaledSymbol_bound (c : Constants) {T : Shell 3 → Spins 3 → ℂ} {C : ℝ}
    (hC : 0 < C) (hT : ∀ k, (∀ j, k j ≠ 0) → ∀ a,
      ‖T k a‖ ≤ C * (∑ j, ‖k j‖) / ∏ j, ‖k j‖) :
    ∃ B : ℝ, 0 < B ∧ ∀ cut k a, (∑ j, k j = 0) →
      ‖scaledSymbol c cut T k a‖ ≤ B / Real.sqrt (responseMinRadius k) := by
  let H := constantScale c
  have hH : 0 < H := constantScale_pos c
  refine ⟨H * C * (3 * Real.sqrt 2), by positivity, fun cut k a hplane => ?_⟩
  by_cases hw : cut.weight k = 0
  · simp only [scaledSymbol, hw, zero_mul, Complex.ofReal_zero, norm_zero]
    positivity
  let P := ∏ j, ‖k j‖
  let R := ∑ j, ‖k j‖
  have hk := (weight_small cut k hw).2
  have hP : 0 < P := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hk j)
  have hw₀ := (weight_bounds cut k).1
  have hw₁ := (weight_bounds cut k).2
  have hScale : 0 ≤ cut.weight k * (H * Real.sqrt P) := by positivity
  rw [scaledSymbol, norm_mul, Complex.norm_real, legScale_eq, Real.norm_of_nonneg hScale]
  calc
    _ ≤ cut.weight k * (H * Real.sqrt P) * (C * R / P) :=
      mul_le_mul_of_nonneg_left (hT k hk a) (by positivity)
    _ ≤ 1 * (H * Real.sqrt P) * (C * R / P) := by gcongr
    _ = (H * C) * (Real.sqrt P * (R / P)) := by ring
    _ = (H * C) * (R / Real.sqrt P) := by rw [sqrt_mul_radius_div R P hP]
    _ ≤ (H * C) * (3 * Real.sqrt 2 / Real.sqrt (responseMinRadius k)) :=
      mul_le_mul_of_nonneg_left (radius_ratio hplane hk) (by positivity)
    _ = _ := by ring

/-- Simultaneous spin and momentum averaging preserves this plane bound. -/
theorem response_average_bound {G : Shell 3 → Spins 3 → ℂ} {B : ℝ}
    (hG : ∀ k a, (∑ j, k j = 0) → ‖G k a‖ ≤ B / Real.sqrt (responseMinRadius k))
    (k : Shell 3) (a : Spins 3) (hk : ∑ j, k j = 0) :
    ‖average G k a‖ ≤ B / Real.sqrt (responseMinRadius k) := by
  let M := B / Real.sqrt (responseMinRadius k)
  have h (σ : Equiv.Perm (Fin 3)) : ‖rotate G σ k a‖ ≤ M := by
    have hp : ∑ j, (k ∘ σ) j = 0 := (Equiv.sum_comp σ k).trans hk
    simpa only [rotate, responseMinRadius_permute] using hG (k ∘ σ) (a ∘ σ) hp
  have hs : ‖∑ σ : Equiv.Perm (Fin 3), rotate G σ k a‖ ≤ 6 * M := by
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin 3), ‖rotate G σ k a‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin 3), M := Finset.sum_le_sum fun σ _ => h σ
      _ = _ := by norm_num [Fintype.card_perm]
  simp only [WhiteSymbol.average, norm_mul]
  rw [show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num [norm_div]]
  exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans_eq (by ring)

/-- Use the Fourier cubic coefficients themselves, with the same whitening and
    shear cutoff as the cut primitive. The second estimate is for their
    spin-symmetric version. -/
theorem response_cut_cubic_symbols (c : Constants) :
    ∃ (T : Shell 3 → Spins 3 → ℂ) (B : ℝ), 0 < B ∧
      (∀ a, Measurable (fun k => T k a)) ∧
      (∀ cut f p, cutDensity c cut (white c.hbar f) p = ∑ a : Spins 3,
        spinTriple (a 0) (a 1) (a 2) (fun k => scaledSymbol c cut T k a) f f f p) ∧
      ∀ cut k a, (∑ j, k j = 0) →
        ‖average (scaledSymbol c cut T) k a‖ ≤ B / Real.sqrt (responseMinRadius k) := by
  obtain ⟨T, C, hC, hm, hT⟩ := cubic_symbol c
  obtain ⟨B, hB, hg⟩ := response_scaledSymbol_bound c hC (fun k hk => (hT k hk).2)
  refine ⟨T, B, hB, hm, fun cut f p => ?_, fun cut k a hk => ?_⟩
  · exact cutDensity_scaledSymbol c cut (fun k hk => (hT k hk).1) f p
  · exact response_average_bound (hg cut) k a hk

end QG.Scalar.Fields
