import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrderWeights

/-! The order correction with arbitrary repetitions at shared modes. -/

noncomputable section
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Fields
open private antiWeight wickWeight sqrt_descFactorial_le_pow divided_weight_bound
  prod_sub_prod_le_sum from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrderWeights

private theorem descFactorial_split (n k l : ℕ) :
    n.descFactorial (k + l) = (n - k).descFactorial l * n.descFactorial k := by
  rw [← Nat.descFactorial_mul_descFactorial (Nat.le_add_right k l), Nat.add_sub_cancel_left]

private theorem descFactorial_shift_bound (a q p : ℕ) (B : ℝ)
    (hB : 0 < B) (ha : (a + q : ℕ) ≤ B) :
    |((a + q).descFactorial p : ℝ) - (a.descFactorial p : ℝ)| ≤ B^p * ((p : ℝ) * q / B) := by
  let x (i : ℕ) : ℝ := ((a + q - i : ℕ) : ℝ) / B
  let y (i : ℕ) : ℝ := ((a - i : ℕ) : ℝ) / B
  have h₀ (n i : ℕ) : 0 ≤ ((n - i : ℕ) : ℝ) / B := by positivity
  have h₁ (n i : ℕ) (hn : (n : ℝ) ≤ B) : ((n - i : ℕ) : ℝ) / B ≤ 1 :=
    (div_le_one hB).mpr ((by exact_mod_cast Nat.sub_le n i : ((n - i : ℕ) : ℝ) ≤ n).trans hn)
  have ha' : (a : ℝ) ≤ B :=
    (by exact_mod_cast Nat.le_add_right a q : (a : ℝ) ≤ (a + q : ℕ)).trans ha
  have hprod (n : ℕ) :
      (∏ i ∈ Finset.range p, ((n - i : ℕ) : ℝ) / B) = (n.descFactorial p : ℝ) / B^p := by
    rw [Finset.prod_div_distrib, Nat.descFactorial_eq_prod_range, Nat.cast_prod, Finset.prod_const,
      Finset.card_range]
  have h := prod_sub_prod_le_sum (Finset.range p) x y
    (fun i => h₀ _ i) (fun i => h₁ _ i ha) (fun i => h₀ _ i) (fun i => h₁ _ i ha')
  change |(∏ i ∈ Finset.range p, ((a + q - i : ℕ) : ℝ) / B) -
    (∏ i ∈ Finset.range p, ((a - i : ℕ) : ℝ) / B)| ≤ ∑ i ∈ Finset.range p, |x i - y i| at h
  rw [hprod, hprod, ← sub_div, abs_div, abs_of_pos (pow_pos hB _)] at h
  rw [mul_comm, ← div_le_iff₀ (pow_pos hB _)]
  refine h.trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range p, (q : ℝ) / B := by
      apply Finset.sum_le_sum
      intro i _
      change |((a + q - i : ℕ) : ℝ) / B - ((a - i : ℕ) : ℝ) / B| ≤ _
      rw [← sub_div, abs_div, abs_of_pos hB]
      apply div_le_div_of_nonneg_right _ hB.le
      have hlow : ((a - i : ℕ) : ℝ) ≤ ((a + q - i : ℕ) : ℝ) := by
        exact_mod_cast (show a - i ≤ a + q - i by omega)
      have hhigh : ((a + q - i : ℕ) : ℝ) ≤ ((a - i : ℕ) : ℝ) + q := by
        exact_mod_cast (show a + q - i ≤ a - i + q by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
      linarith
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc]

/-- The unmatched slots carry the same square-root weight in either order.
The matched slots leave two falling factorials whose starting counts differ by `p+k`. -/
private theorem order_weight_canonical (a p k : ℕ) (B : ℝ)
    (hB : 0 < B) (ha : (a + (p + k) : ℕ) ≤ B^2) :
    |antiWeight a (a+k) p (p+k) - wickWeight a (a+k) p (p+k)| ≤
      B^(p+(p+k)) * ((p : ℝ) * (p+k : ℕ) / B^2) := by
  have hanti : antiWeight a (a+k) p (p+k) =
      ((a+(p+k)).descFactorial p : ℝ) * Real.sqrt ((a+k).descFactorial k) := by
    unfold antiWeight
    rw [descFactorial_split (a+(p+k)) p k,
      show a + (p + k) - p = a + k by omega,
      show a + k + p = a + (p + k) by omega, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    rw [mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  have hwick : wickWeight a (a+k) p (p+k) =
      (a.descFactorial p : ℝ) * Real.sqrt ((a+k).descFactorial k) := by
    unfold wickWeight
    rw [show p + k = k + p by omega, descFactorial_split (a+k) k p,
      Nat.add_sub_cancel_right, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      ← mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsqrt : Real.sqrt ((a+k).descFactorial k) ≤ B^k :=
    sqrt_descFactorial_le_pow _ _ B hB.le
      ((by exact_mod_cast (show a + k ≤ a + (p + k) by omega) :
        ((a + k : ℕ) : ℝ) ≤ (a + (p + k) : ℕ)).trans ha)
  rw [hanti, hwick, ← sub_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ ((B^2)^p * ((p : ℝ) * (p+k : ℕ) / B^2)) * B^k :=
      mul_le_mul (descFactorial_shift_bound a (p+k) p (B^2) (sq_pos_of_pos hB) ha)
        hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [← pow_mul, two_mul, ← add_assoc, pow_add]; ring

private theorem order_weight_multiplicity (a b p q : ℕ) (B : ℝ)
    (h : a + q = b + p) (hB : 0 < B) (ha : (a + q : ℕ) ≤ B^2) :
    |antiWeight a b p q - wickWeight a b p q| ≤ B^(p+q) * ((p : ℝ) * q / B^2) := by
  by_cases hpq : p ≤ q
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
    have hb : b = a + k := by omega
    subst b
    exact order_weight_canonical a p k B hB ha
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hpq))
    have ha' : a = b + k := by omega
    subst a
    have hb : ((b + (q + k) : ℕ) : ℝ) ≤ B^2 := h ▸ ha
    simpa only [antiWeight, wickWeight, mul_comm, Nat.add_comm (q + k) q] using
      order_weight_canonical b q k B hB hb

section Joint
variable {J : Type*} [Fintype J] (I : J → Type*)
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- The number of choices of two opposite-sign slots at the same mode,
counting repeated slots separately. -/
def responseCalibrationPairedSlots (p q : ∀ j, I j → ℕ) : ℕ :=
  ∑ j, ∑ i, p j i * q j i

omit [∀ j, DecidableEq (I j)] in
/-- Quintic order correction with multiplicities on both signs, at the original input caps. -/
theorem responseCalibration_five_order_multiplicity_entry_le (a b p q : ∀ j, I j → ℕ)
    (n : J → ℕ) (hn : ∀ j, ∑ i, a j i ≤ n j)
    (hdeg : ∑ j, ∑ i, (p j i + q j i) = 5)
    (r M : ℝ) (hr : 0 < r) (hM : 1 ≤ M)
    (hscale : ∀ j, (n j + 5 : ℕ) ≤ (M*r)^2) :
    ‖responseCalibrationDividedEntry I a b p q r - responseCalibrationWickEntry I a b p q r‖ ≤
      M^5 * responseCalibrationPairedSlots I p q / r^2 := by
  classical
  rw [responseCalibration_divided_entry_weights, responseCalibrationWickEntry]
  by_cases hab : a + q = b + p
  · simp only [hab, ite_true, ← Complex.ofReal_sub, Complex.norm_real]
    let deg (w : Σ j, I j) := p w.1 w.2 + q w.1 w.2
    let C (w : Σ j, I j) : ℝ := (p w.1 w.2 : ℝ) * q w.1 w.2
    let x (w : Σ j, I j) := r⁻¹^deg w * antiWeight (a w.1 w.2) (b w.1 w.2) (p w.1 w.2) (q w.1 w.2)
    let y (w : Σ j, I j) := r⁻¹^deg w * wickWeight (a w.1 w.2) (b w.1 w.2) (p w.1 w.2) (q w.1 w.2)
    let X (w : Σ j, I j) := x w / M^deg w
    let Y (w : Σ j, I j) := y w / M^deg w
    have hM₀ : 0 < M := zero_lt_one.trans_le hM
    have hD : ∑ w, deg w = 5 := by
      rw [Fintype.sum_sigma (fun w => deg w)]
      exact hdeg
    have hcap (w : Σ j, I j) : (a w.1 w.2 + q w.1 w.2 : ℕ) ≤ (M*r)^2 := by
      have hw : deg w ≤ 5 := by
        rw [← hD]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
      have hq : q w.1 w.2 ≤ 5 := (Nat.le_add_left _ _).trans hw
      have ha : a w.1 w.2 ≤ n w.1 :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w.2)).trans (hn w.1)
      exact
        (by exact_mod_cast Nat.add_le_add ha hq : ((a w.1 w.2 + q w.1 w.2 : ℕ) : ℝ) ≤
          (n w.1 + 5 : ℕ)).trans (hscale w.1)
    have hP (w : Σ j, I j) : 0 ≤ x w ∧ x w ≤ M^deg w ∧ 0 ≤ y w ∧ y w ≤ M^deg w := by
      have hab' : a w.1 w.2 + q w.1 w.2 = b w.1 w.2 + p w.1 w.2 :=
        congrFun (congrFun hab w.1) w.2
      exact divided_weight_bound _ _ _ _ r M hr hM₀.le (hcap w) (hab' ▸ hcap w)
    have hX₀ (w : Σ j, I j) : 0 ≤ X w := div_nonneg (hP w).1 (pow_nonneg hM₀.le _)
    have hX₁ (w : Σ j, I j) : X w ≤ 1 := (div_le_one (pow_pos hM₀ _)).mpr (hP w).2.1
    have hY₀ (w : Σ j, I j) : 0 ≤ Y w := div_nonneg (hP w).2.2.1 (pow_nonneg hM₀.le _)
    have hY₁ (w : Σ j, I j) : Y w ≤ 1 := (div_le_one (pow_pos hM₀ _)).mpr (hP w).2.2.2
    have hXY (w : Σ j, I j) : |X w - Y w| ≤ C w / r^2 := by
      have hab' : a w.1 w.2 + q w.1 w.2 = b w.1 w.2 + p w.1 w.2 :=
        congrFun (congrFun hab w.1) w.2
      have hB := mul_pos hM₀ hr
      have hcancel : (r⁻¹ ^ deg w / M ^ deg w) * (M*r)^deg w = 1 := by
        rw [← div_pow, ← mul_pow, show (r⁻¹ / M) * (M*r) = 1 by field_simp, one_pow]
      dsimp only [X, Y, x, y]
      rw [← sub_div, ← mul_sub, abs_div, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ r⁻¹ ^ deg w),
        abs_of_pos (pow_pos hM₀ _), mul_div_right_comm]
      refine (mul_le_mul_of_nonneg_left
        (order_weight_multiplicity _ _ _ _ (M*r) hab' hB (hcap w)) (by positivity)).trans ?_
      change (r⁻¹ ^ deg w / M ^ deg w) * ((M*r)^deg w * (C w / (M*r)^2)) ≤ C w / r^2
      rw [← mul_assoc, hcancel, one_mul]
      exact div_le_div_of_nonneg_left (by dsimp [C]; positivity) (sq_pos_of_pos hr)
        (pow_le_pow_left₀ hr.le (le_mul_of_one_le_left hr.le hM) 2)
    have hProd (u : (Σ j, I j) → ℝ) :
        (∏ w, u w / M ^ deg w) = (∏ w, u w) / M^5 := by
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hD]
    have hPX : (∏ w, x w) = M^5 * ∏ w, X w := by
      rw [show (∏ w, X w) = (∏ w, x w) / M^5 from hProd x, mul_div_cancel₀ _ (pow_ne_zero _ hM₀.ne')]
    have hPY : (∏ w, y w) = M^5 * ∏ w, Y w := by
      rw [show (∏ w, Y w) = (∏ w, y w) / M^5 from hProd y, mul_div_cancel₀ _ (pow_ne_zero _ hM₀.ne')]
    have hSum : (∑ w, C w) = (responseCalibrationPairedSlots I p q : ℝ) := by
      rw [Fintype.sum_sigma (fun w => C w), responseCalibrationPairedSlots, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [C, Nat.cast_mul]
    change |(∏ j, ∏ i, x ⟨j,i⟩) - ∏ j, ∏ i, y ⟨j,i⟩| ≤ _
    rw [← Fintype.prod_sigma x, ← Fintype.prod_sigma y, hPX, hPY, ← mul_sub, abs_mul,
      abs_of_nonneg (pow_nonneg hM₀.le _), mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hM₀.le _)
    refine (prod_sub_prod_le_sum Finset.univ X Y hX₀ hX₁ hY₀ hY₁).trans ?_
    rw [← hSum, Finset.sum_div]
    exact Finset.sum_le_sum fun w _ => hXY w
  · simp only [hab, ite_false, sub_self, norm_zero]
    positivity


omit [∀ j, DecidableEq (I j)] in
theorem responseCalibration_five_paired_slots_le_six (p q : ∀ j, I j → ℕ)
    (hdeg : ∑ j, ∑ i, (p j i + q j i) = 5) :
    responseCalibrationPairedSlots I p q ≤ 6 := by
  let P : (Σ j, I j) → ℕ := fun w => p w.1 w.2
  let Q : (Σ j, I j) → ℕ := fun w => q w.1 w.2
  let nP := ∑ w, P w
  let nQ := ∑ w, Q w
  have htot : nP + nQ = 5 := by
    rw [← Finset.sum_add_distrib]
    rw [Fintype.sum_sigma]
    exact hdeg
  have hprod : nP * nQ ≤ 6 := by
    have hp : nP ≤ 5 := by omega
    interval_cases nP <;> omega
  refine le_trans ?_ hprod
  rw [responseCalibrationPairedSlots, ← Fintype.sum_sigma (fun w => P w * Q w)]
  change (∑ w, P w * Q w) ≤ (∑ w, P w) * nQ
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ =>
    Nat.mul_le_mul_left (P w) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))

end Joint
end QG.Scalar.Fields
