import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPhysicalSpan

/-! Real occupation weights for the two orders of the same divided word. -/

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open private calibrationFactorialRoot from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOccupationMoments

private def antiWeight (a b p q : ℕ) : ℝ :=
  Real.sqrt ((a + q).descFactorial q) * Real.sqrt ((b + p).descFactorial p)

private def wickWeight (a b p q : ℕ) : ℝ :=
  Real.sqrt (a.descFactorial p) * Real.sqrt (b.descFactorial q)

private theorem factorial_root_step (a q : ℕ) :
    Real.sqrt (a.factorial : ℝ) * Real.sqrt ((a + q).descFactorial q) =
      Real.sqrt ((a + q).factorial : ℝ) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_left q a)
  rw [Nat.add_sub_cancel_right] at h
  rw [h]

private theorem antiWeight_eq (a b p q : ℕ) (h : a + q = b + p) :
    (antiWeight a b p q : ℂ) = ((a + q).factorial : ℂ) /
      ((Real.sqrt (a.factorial : ℝ) : ℂ) * (Real.sqrt (b.factorial : ℝ) : ℂ)) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
  apply congrArg Complex.ofReal
  apply (eq_div_iff (by positivity)).2
  calc
    _ = (Real.sqrt (a.factorial : ℝ) * Real.sqrt ((a + q).descFactorial q)) *
        (Real.sqrt (b.factorial : ℝ) * Real.sqrt ((b + p).descFactorial p)) := by
      unfold antiWeight
      ring
    _ = ((a + q).factorial : ℝ) := by
      rw [factorial_root_step, factorial_root_step, ← h, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]


private theorem antiWeight_single_overlap (a b p q : ℕ) (h : a + q = b + p)
    (hsmall : 0 < p → 0 < q → p = 1 ∧ q = 1) :
    antiWeight a b p q - wickWeight a b p q = if 0 < p ∧ 0 < q then 1 else 0 := by
  by_cases hp : p = 0
  · subst p
    have h' : a + q = b := by simpa using h
    simp [antiWeight, wickWeight, h']
  by_cases hq : q = 0
  · subst q
    have h' : b + p = a := by simpa using h.symm
    simp [antiWeight, wickWeight, h']
  have hpositive := And.intro (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq)
  obtain ⟨rfl, rfl⟩ := hsmall hpositive.1 hpositive.2
  have h' : a = b := by omega
  subst b
  simp only [antiWeight, wickWeight, Nat.descFactorial_one, ← pow_two,
    Real.sq_sqrt (Nat.cast_nonneg _), ite_eq_left hpositive, Nat.cast_add, Nat.cast_one]
  rw [Real.sq_sqrt (by positivity : 0 ≤ (a : ℝ) + 1)]
  ring

private theorem sqrt_descFactorial_le_pow (n k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hn : (n : ℝ) ≤ B^2) : Real.sqrt (n.descFactorial k) ≤ B^k := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨pow_nonneg hB _, ?_⟩
  rw [← pow_mul, mul_comm k, pow_mul]
  calc
    (n.descFactorial k : ℝ) ≤ (n : ℝ)^k := by exact_mod_cast Nat.descFactorial_le_pow n k
    _ ≤ (B^2)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) hn _

private theorem divided_weight_bound (a b p q : ℕ) (r M : ℝ)
    (hr : 0 < r) (hM : 0 ≤ M) (ha : (a + q : ℕ) ≤ (M*r)^2)
    (hb : (b + p : ℕ) ≤ (M*r)^2) :
    0 ≤ r⁻¹^(p+q) * antiWeight a b p q ∧ r⁻¹^(p+q) * antiWeight a b p q ≤ M^(p+q) ∧
    0 ≤ r⁻¹^(p+q) * wickWeight a b p q ∧ r⁻¹^(p+q) * wickWeight a b p q ≤ M^(p+q) := by
  have hn : 0 ≤ r⁻¹^(p+q) := pow_nonneg (inv_nonneg.mpr hr.le) _
  have hB : 0 ≤ M*r := mul_nonneg hM hr.le
  have hs : r⁻¹^(p+q) * ((M*r)^q * (M*r)^p) = M^(p+q) := by
    rw [← pow_add, add_comm q p, ← mul_pow, mul_comm M r, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have ha₀ : (a : ℝ) ≤ (M*r)^2 :=
    (by exact_mod_cast Nat.le_add_right a q : (a : ℝ) ≤ (a + q : ℕ)).trans ha
  have hb₀ : (b : ℝ) ≤ (M*r)^2 :=
    (by exact_mod_cast Nat.le_add_right b p : (b : ℝ) ≤ (b + p : ℕ)).trans hb
  refine ⟨mul_nonneg hn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ?_,
    mul_nonneg hn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ?_⟩
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (pow_nonneg hB _)) hn).trans_eq hs
    · exact sqrt_descFactorial_le_pow (a+q) q _ hB ha
    · exact sqrt_descFactorial_le_pow (b+p) p _ hB hb
  · rw [← hs, mul_comm ((M*r)^q)]
    apply mul_le_mul_of_nonneg_left _ hn
    exact mul_le_mul (sqrt_descFactorial_le_pow a p _ hB ha₀)
      (sqrt_descFactorial_le_pow b q _ hB hb₀) (Real.sqrt_nonneg _) (pow_nonneg hB _)

private theorem prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx₀ : ∀ i, 0 ≤ x i) (hx₁ : ∀ i, x i ≤ 1) (hy₀ : ∀ i, 0 ≤ y i) (hy₁ : ∀ i, y i ≤ 1) :
    |(∏ i ∈ s, x i) - ∏ i ∈ s, y i| ≤ ∑ i ∈ s, |x i - y i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hy : |∏ k ∈ s, y k| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun k _ => hy₀ k)]
      exact Finset.prod_le_one₀ (fun k _ => hy₀ k) (fun k _ => hy₁ k)
    calc
      _ = |(x i - y i) * (∏ k ∈ s, y k) + x i * ((∏ k ∈ s, x k) - ∏ k ∈ s, y k)| := by
        congr 1
        ring
      _ ≤ |x i - y i| * |∏ k ∈ s, y k| + x i * |(∏ k ∈ s, x k) - ∏ k ∈ s, y k| := by
        simpa only [abs_mul, abs_of_nonneg (hx₀ i)] using
          abs_add_le ((x i - y i) * (∏ k ∈ s, y k)) (x i * ((∏ k ∈ s, x k) - ∏ k ∈ s, y k))
      _ ≤ _ := add_le_add
        ((mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans_eq (mul_one _))
        ((mul_le_mul_of_nonneg_right (hx₁ i) (abs_nonneg _)).trans ((one_mul _).trans_le ih))

section Joint
variable {J : Type*} [Fintype J] (I : J → Type*)
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- The normalized occupation coefficient of the creator-left word.
The condition is the same shift as for the annihilator-left word;
a forbidden intermediate occupation gives a zero falling factorial. -/
def responseCalibrationWickEntry (a b p q : ∀ j, I j → ℕ) (r : ℝ) : ℂ :=
  if a + q = b + p then
    ((∏ j, ∏ i, r⁻¹ ^ (p j i + q j i) * wickWeight (a j i) (b j i) (p j i) (q j i) : ℝ) : ℂ)
  else 0

omit [∀ j, DecidableEq (I j)] in
/-- The coherent Gaussian entry is the product of actual occupation
raising and lowering weights, in annihilator-left order. -/
theorem responseCalibration_divided_entry_weights (a b p q : ∀ j, I j → ℕ) (r : ℝ) :
    responseCalibrationDividedEntry I a b p q r =
      if a + q = b + p then
        ((∏ j, ∏ i, r⁻¹ ^ (p j i + q j i) * antiWeight (a j i) (b j i) (p j i) (q j i) : ℝ) : ℂ)
      else 0 := by
  classical
  by_cases hab : a + q = b + p
  · simp only [responseCalibrationDividedEntry, hab, ite_true, Complex.ofReal_prod,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, calibrationFactorialRoot,
      ← Finset.prod_mul_distrib]
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi : a j i + q j i = b j i + p j i := congrFun (congrFun hab j) i
    rw [antiWeight_eq _ _ _ _ hi]
  · simp [responseCalibrationDividedEntry, hab]


/-- A contraction is available at a coordinate appearing on both sides
of the word. For single overlaps it removes exactly one slot of each sign. -/
def responseCalibrationContractions (p q : ∀ j, I j → ℕ) : ℕ :=
  ∑ j, ∑ i, if 0 < p j i ∧ 0 < q j i then 1 else 0

omit [∀ j, DecidableEq (I j)] in
/-- Normal-order correction for a quintic with no repeated same-sign
slot on an overlapping coordinate. This allows the inner pair to
contract and the incident `H,H` pair to contract independently. The
only count hypothesis is the original occupied endpoint's cap. -/
theorem responseCalibration_five_order_entry_le (a b p q : ∀ j, I j → ℕ)
    (n : J → ℕ) (hn : ∀ j, ∑ i, a j i ≤ n j)
    (hdeg : ∑ j, ∑ i, (p j i + q j i) = 5)
    (hsmall : ∀ j i, 0 < p j i → 0 < q j i → p j i = 1 ∧ q j i = 1)
    (r M : ℝ) (hr : 0 < r) (hM : 1 ≤ M)
    (hscale : ∀ j, (n j + 5 : ℕ) ≤ (M*r)^2) :
    ‖responseCalibrationDividedEntry I a b p q r - responseCalibrationWickEntry I a b p q r‖ ≤
      M^5 * responseCalibrationContractions I p q / r^2 := by
  classical
  rw [responseCalibration_divided_entry_weights, responseCalibrationWickEntry]
  by_cases hab : a + q = b + p
  · simp only [hab, ite_true, ← Complex.ofReal_sub, Complex.norm_real]
    let deg (w : Σ j, I j) := p w.1 w.2 + q w.1 w.2
    let C (w : Σ j, I j) : ℝ := if 0 < p w.1 w.2 ∧ 0 < q w.1 w.2 then 1 else 0
    let x (w : Σ j, I j) := r⁻¹^deg w * antiWeight (a w.1 w.2) (b w.1 w.2) (p w.1 w.2) (q w.1 w.2)
    let y (w : Σ j, I j) := r⁻¹^deg w * wickWeight (a w.1 w.2) (b w.1 w.2) (p w.1 w.2) (q w.1 w.2)
    let X (w : Σ j, I j) := x w / M^deg w
    let Y (w : Σ j, I j) := y w / M^deg w
    have hM₀ : 0 < M := zero_lt_one.trans_le hM
    have hD : ∑ w, deg w = 5 := by
      rw [Fintype.sum_sigma (fun w => deg w)]
      exact hdeg
    have hP (w : Σ j, I j) : 0 ≤ x w ∧ x w ≤ M^deg w ∧ 0 ≤ y w ∧ y w ≤ M^deg w := by
      have hw : deg w ≤ 5 := by
        rw [← hD]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
      have hq : q w.1 w.2 ≤ 5 := (Nat.le_add_left _ _).trans hw
      have ha : a w.1 w.2 ≤ n w.1 :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w.2)).trans (hn w.1)
      have hab' : a w.1 w.2 + q w.1 w.2 = b w.1 w.2 + p w.1 w.2 :=
        congrFun (congrFun hab w.1) w.2
      have hc : (a w.1 w.2 + q w.1 w.2 : ℕ) ≤ (M*r)^2 :=
        (by exact_mod_cast Nat.add_le_add ha hq : ((a w.1 w.2 + q w.1 w.2 : ℕ) : ℝ) ≤
          (n w.1 + 5 : ℕ)).trans (hscale w.1)
      exact divided_weight_bound _ _ _ _ r M hr hM₀.le hc (hab' ▸ hc)
    have hX₀ (w : Σ j, I j) : 0 ≤ X w := div_nonneg (hP w).1 (pow_nonneg hM₀.le _)
    have hX₁ (w : Σ j, I j) : X w ≤ 1 := (div_le_one (pow_pos hM₀ _)).mpr (hP w).2.1
    have hY₀ (w : Σ j, I j) : 0 ≤ Y w := div_nonneg (hP w).2.2.1 (pow_nonneg hM₀.le _)
    have hY₁ (w : Σ j, I j) : Y w ≤ 1 := (div_le_one (pow_pos hM₀ _)).mpr (hP w).2.2.2
    have hXY (w : Σ j, I j) : |X w - Y w| ≤ C w / r^2 := by
      have hab' : a w.1 w.2 + q w.1 w.2 = b w.1 w.2 + p w.1 w.2 :=
        congrFun (congrFun hab w.1) w.2
      dsimp only [X, Y, x, y]
      rw [← sub_div, ← mul_sub, antiWeight_single_overlap _ _ _ _ hab' (hsmall w.1 w.2)]
      by_cases h : 0 < p w.1 w.2 ∧ 0 < q w.1 w.2
      · obtain ⟨hp, hq⟩ := hsmall w.1 w.2 h.1 h.2
        dsimp only [C]
        simp only [deg, hp, hq, Nat.reduceAdd, inv_pow]
        change |((r^2)⁻¹ * 1) / M^2| ≤ 1 / r^2
        rw [mul_one, abs_of_nonneg (by positivity), one_div]
        exact div_le_self (inv_nonneg.mpr (sq_nonneg r)) (one_le_pow₀ hM)
      · simp [C, h]
    have hProd (u : (Σ j, I j) → ℝ) :
        (∏ w, u w / M ^ deg w) = (∏ w, u w) / M^5 := by
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hD]
    have hPX : (∏ w, x w) = M^5 * ∏ w, X w := by
      rw [show (∏ w, X w) = (∏ w, x w) / M^5 from hProd x, mul_div_cancel₀ _ (pow_ne_zero _ hM₀.ne')]
    have hPY : (∏ w, y w) = M^5 * ∏ w, Y w := by
      rw [show (∏ w, Y w) = (∏ w, y w) / M^5 from hProd y, mul_div_cancel₀ _ (pow_ne_zero _ hM₀.ne')]
    have hSum : (∑ w, C w) = (responseCalibrationContractions I p q : ℝ) := by
      rw [Fintype.sum_sigma (fun w => C w), responseCalibrationContractions, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0 < p j i ∧ 0 < q j i <;> simp [C, h]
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
theorem responseCalibration_five_contractions_le_two (p q : ∀ j, I j → ℕ)
    (hdeg : ∑ j, ∑ i, (p j i + q j i) = 5) :
    responseCalibrationContractions I p q ≤ 2 := by
  have h : 2 * responseCalibrationContractions I p q ≤ 5 := by
    rw [responseCalibrationContractions, Finset.mul_sum, ← hdeg]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    split <;> omega
  omega

end Joint
end QG.Scalar.Fields
