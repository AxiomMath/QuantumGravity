import QG.Scalar.Fields.Returns.Sharp.SharpPrincipalGuard

/-! Uniform exclusion of the principal guard on the auxiliary copies and
the fixed-width entry and flight supports of Volume I. -/

noncomputable section

open Filter

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH Fields

set_option autoImplicit false

variable {c : Constants} {t b : ℝ}

private theorem high_ratio (ht : 0 < t) {h : ℝ} (hh : 0 ≤ h) :
    t / (1+t) * (if t ≤ h then h else 0) ≤ h^2 / (1+h) := by
  split_ifs with hth
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hth hh]
  · rw [mul_zero]
    positivity

private theorem high_moment (ht : 0 < t) {m : ℝ} {n : ℕ} (k : Shell n)
    (h : b*m ≤ ∑ i, if t ≤ frequency c (k i) then frequency c (k i) else 0) :
    ((64/65 : ℝ)^32 * (t/(1+t) * b)) * m ≤ Guard.B c k ∧
      Guard.B c k ≤ ∑ i, frequency c (k i)^2 := by
  obtain ⟨lo, hi, _⟩ := guardB_bounds c k
  constructor
  · refine le_trans ?_ lo
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t / (1+t))).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => high_ratio ht
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  · refine hi.trans (Finset.sum_le_sum fun i _ => ?_)
    exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

/-- One threshold works at every count and every schedule. A positive
share of the scale in modes above t forces the rounded second moment
above the guard bound and puts the square above J. For a maximum leg
of at most √m the vector also misses the forty-label projection. -/
theorem reserve_threshold (c : Constants) (J : ℝ) (ht : 0 < t) (hb : 0 < b) :
    ∀ᶠ m : ℝ in atTop, ∀ {n : ℕ} (k : Shell n),
      b*m ≤ (∑ i, if t ≤ frequency c (k i) then frequency c (k i) else 0) →
      Body.energy c k ≤ m^(9/8 : ℝ) →
      (∀ (s : Schedule) (base : ℝ), ¬ Guard.sharp c s base J k) ∧
      J ≤ ∑ i, frequency c (k i)^2 ∧
      ((∀ i, frequency c (k i) ≤ m^(1/2 : ℝ)) →
        ∀ i, frequency c (k i) < (1/40) * Body.energy c k) := by
  let α := (64/65 : ℝ)^32 * (t/(1+t) * b)
  have ha : 0 < α := by unfold α; positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (J/α),
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/32)).eventually (gt_mem_nhds ha),
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).eventually
      (gt_mem_nhds (by positivity : 0 < (1/40:ℝ)*b))] with m hm hJ hgap hleg n k high upper
  obtain ⟨lower, square⟩ := high_moment ht k high
  refine ⟨?_, ((div_le_iff₀' ha).mp hJ).trans (lower.trans square), ?_⟩
  · intro s base guard
    have hA : 0 ≤ Guard.A c k := by
      unfold Guard.A sumEnergy
      exact Finset.sum_nonneg fun i _ => rounded_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (k i)))
    have hD : Guard.A c k ≤ m^(9/8 : ℝ) := (guardA_bounds c k).2.1.trans upper
    have small : Guard.A c k ^ (3/4 : ℝ) < α*m := calc
      _ ≤ (m^(9/8 : ℝ))^(3/4 : ℝ) := Real.rpow_le_rpow hA hD (by norm_num)
      _ = m^(-(5/32 : ℝ)) * m := by
        rw [← Real.rpow_mul hm.le, ← Real.rpow_add_one hm.ne']
        congr 1
        norm_num
      _ < _ := mul_lt_mul_of_pos_right hgap hm
    exact (small.trans_le lower).not_ge
      ((le_add_of_nonneg_left zero_le_one).trans guard.2.1)
  · intro legs i
    have hD : b*m ≤ Body.energy c k := high.trans <| Finset.sum_le_sum fun j _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    calc
      _ ≤ m^(1/2 : ℝ) := legs i
      _ = m^(-(1/2 : ℝ)) * m := by
        rw [← Real.rpow_add_one hm.ne']
        congr 1
        norm_num
      _ < (1/40*b)*m := mul_lt_mul_of_pos_right hleg hm
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD (by norm_num)

end QG.Scalar.Integration.RegisteredPrincipalVacancies
