import QG.Scalar.Measurements.Stations.Writing.StationFlagLevels

/-! The two letter coefficients and their product normalization and first number moment. -/

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

abbrev StationLetterIndex (ι : Type) := ι → Fin 3

def stationLetterNumber {ι : Type} (a : ℕ) (r : StationLetterIndex ι) (j : ι) : ℕ := a * (r j).val

theorem stationLetterNumber_injective {ι : Type} {a : ℕ} (ha : 0 < a) :
    Function.Injective (stationLetterNumber (ι := ι) a) := by
  intro r s h
  funext j
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left ha (congrFun h j))

def stationLetterWeight {ι : Type} [Fintype ι] (a : ℕ) (b : ι → Bit)
    (r : StationLetterIndex ι) : ℂ :=
  ∏ j, (letterCoeff a (b j) (stationLetterNumber a r j) : ℂ)

private theorem stationLetterLocal_gram {a : ℕ} (ha : 0 < a) (b d : Bit) :
    ∑ r : Fin 3, (letterCoeff a b (a * r.val) * letterCoeff a d (a * r.val) : ℝ) =
      if b = d then 1 else 0 := by
  have hs : ((Real.sqrt 2)⁻¹)^2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have ha₀ : a ≠ 0 := ha.ne'
  have ha₁ : a ≠ 2*a := by omega
  have hcomm : a*2 = 2*a := by omega
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_succ, letterCoeff, ha₀, ha₁, hcomm, ← _root_.sq, hs] <;> norm_num
  have h : ({x : Fin 3 | x.val = 1} : Finset (Fin 3)) = {1} := by decide
  rw [h, Finset.card_singleton]

private theorem stationLetterLocal_second {a : ℕ} (ha : 0 < a) (b d : Bit) :
    ∑ r : Fin 3, (2 * ((a * r.val : ℕ) : ℝ) + 1) *
      (letterCoeff a b (a * r.val) * letterCoeff a d (a * r.val)) =
      if b = d then 2*(a : ℝ)+1 else 0 := by
  have hs : ((Real.sqrt 2)⁻¹)^2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have ha₀ : a ≠ 0 := ha.ne'
  have ha₁ : a ≠ 2*a := by omega
  have hcomm : a*2 = 2*a := by omega
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_succ, letterCoeff, ha₀, ha₁, hcomm, ← _root_.sq, hs];
    ring

private theorem stationLetterWeight_mul {ι : Type} [Fintype ι] (a : ℕ) (b d : ι → Bit)
    (r : StationLetterIndex ι) :
    conj (stationLetterWeight a b r) * stationLetterWeight a d r =
      ∏ j, ((letterCoeff a (b j) (stationLetterNumber a r j) *
        letterCoeff a (d j) (stationLetterNumber a r j) : ℝ) : ℂ) := by
  simp only [stationLetterWeight, map_prod, Complex.conj_ofReal, ← Finset.prod_mul_distrib, Complex.ofReal_mul]

private theorem stationLetterWeight_sumProd {ι : Type} [Fintype ι] (g : ι → Fin 3 → ℂ) :
    (∑ r : StationLetterIndex ι, ∏ j, g j (r j)) = ∏ j, ∑ t, g j t := by
  simpa only [Fintype.piFinset_univ] using (Finset.sum_prod_piFinset (ι := ι) Finset.univ g)

theorem stationLetterWeight_gram {ι : Type} [Fintype ι] {a : ℕ} (ha : 0 < a) (b d : ι → Bit) :
    (∑ r : StationLetterIndex ι, conj (stationLetterWeight a b r) * stationLetterWeight a d r) =
      if b = d then 1 else 0 := by
  simp_rw [stationLetterWeight_mul]
  rw [show (∑ r : StationLetterIndex ι, ∏ j, ((letterCoeff a (b j) (stationLetterNumber a r j) *
      letterCoeff a (d j) (stationLetterNumber a r j) : ℝ) : ℂ)) =
      ∏ j, ∑ t : Fin 3, ((letterCoeff a (b j) (a*t.val) * letterCoeff a (d j) (a*t.val) : ℝ) : ℂ) from
    stationLetterWeight_sumProd (fun j t => ((letterCoeff a (b j) (a*t.val) * letterCoeff a (d j) (a*t.val) : ℝ) : ℂ))]
  simp_rw [← Complex.ofReal_sum, stationLetterLocal_gram ha]
  by_cases h : b = d
  · subst d
    simp
  · have hj : ∃ j, b j ≠ d j := Function.ne_iff.mp h
    obtain ⟨j, h⟩ := hj
    rw [ite_eq_right (fun heq => h (congrFun heq j))]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [h]

theorem stationLetterWeight_second {ι : Type} [Fintype ι] {a : ℕ} (ha : 0 < a)
    (b d : ι → Bit) (i : ι) :
    (∑ r : StationLetterIndex ι, (2*(stationLetterNumber a r i : ℂ)+1) *
      (conj (stationLetterWeight a b r) * stationLetterWeight a d r)) =
      if b = d then 2*(a : ℂ)+1 else 0 := by
  let w (j : ι) (t : Fin 3) : ℂ :=
    ((letterCoeff a (b j) (a*t.val) * letterCoeff a (d j) (a*t.val) : ℝ) : ℂ)
  let f (t : Fin 3) : ℂ := 2*((a*t.val : ℕ) : ℂ)+1
  let g (j : ι) (t : Fin 3) := if j = i then f t * w j t else w j t
  have hprod (r : StationLetterIndex ι) : f (r i) * (∏ j, w j (r j)) = ∏ j, g j (r j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [← mul_assoc, show g i (r i) = f (r i) * w i (r i) by simp [g]]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [g, (Finset.mem_erase.mp hj).1]
  have hSum (j : ι) : (∑ t, g j t) =
      if j = i then (if b j = d j then 2*(a : ℂ)+1 else 0) else if b j = d j then 1 else 0 := by
    by_cases hj : j = i
    · subst j
      simp only [g, ite_true, w, f]
      have he := congrArg (fun r : ℝ => (r : ℂ)) (stationLetterLocal_second ha (b i) (d i))
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero, apply_ite Complex.ofReal] using he
    · simp only [g, hj, ite_false, w, ← Complex.ofReal_sum]
      rw [stationLetterLocal_gram ha]
      split <;> simp
  simp_rw [stationLetterWeight_mul]
  change (∑ r : StationLetterIndex ι, f (r i) * ∏ j, w j (r j)) = _
  simp_rw [hprod]
  rw [stationLetterWeight_sumProd]
  simp_rw [hSum]
  by_cases h : b = d
  · subst d
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj]

end QG.Scalar.Measurements.Stations
