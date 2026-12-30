import QG.ScalarModel.Processes

/-! Selection of one rapid error for all stationary rows. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

/-- An upward-closed bound with estimates at each polynomial order
admits a single positive rapid bound. Attainment of the infimum is unnecessary. -/
theorem pilotRim_choose_rapid_bound (good : ℕ → ℝ → Prop)
    (mono : ∀ {n a b}, good n a → a ≤ b → good n b)
    (rates : ∀ m : ℕ, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, good n (C/(n:ℝ)^m)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ rapid atTop (fun n : ℕ => (n:ℝ)) ε ∧
      ∀ᶠ n : ℕ in atTop, good n (ε n) := by
  let admissible (n : ℕ) : Set ℝ := {a | 0 ≤ a ∧ good n a}
  let padding (n : ℕ) : ℝ := (((n:ℝ) + 1)^n)⁻¹
  let ε (n : ℕ) : ℝ := max 0 (sInf (admissible n)) + padding n
  have hPadding (n : ℕ) : 0 < padding n := by dsimp [padding]; positivity
  have hε (n : ℕ) : 0 < ε n := add_pos_of_nonneg_of_pos (le_max_left _ _) (hPadding n)
  have hBdd (n : ℕ) : BddBelow (admissible n) := ⟨0, fun _ h => h.1⟩
  refine ⟨ε,hε,?_,?_⟩
  · intro p _
    let m := ⌈p⌉₊
    obtain ⟨C,hC,hRates⟩ := rates m
    refine ⟨C+1,by positivity,?_⟩
    filter_upwards [hRates, eventually_ge_atTop (max 1 m)] with n hn hLarge
    have hn₁ : (1:ℝ) ≤ n := Nat.one_le_cast.mpr ((le_max_left _ _).trans hLarge)
    have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn₁
    have hRate₀ : 0 ≤ C/(n:ℝ)^m := div_nonneg hC (pow_nonneg hn₀.le _)
    have hInf := csInf_le (hBdd n) (show C/(n:ℝ)^m ∈ admissible n from ⟨hRate₀,hn⟩)
    have hPow : (n:ℝ)^m ≤ ((n:ℝ)+1)^n :=
      (pow_le_pow_right₀ hn₁ ((le_max_right _ _).trans hLarge)).trans
        (pow_le_pow_left₀ hn₀.le (le_add_of_nonneg_right zero_le_one) _)
    have hPad : padding n ≤ ((n:ℝ)^m)⁻¹ := inv_anti₀ (pow_pos hn₀ _) hPow
    have hRate : ε n ≤ (C+1)*(n:ℝ)^(-(m:ℝ)) := by
      rw [Real.rpow_neg hn₀.le,Real.rpow_natCast,add_mul,one_mul,← div_eq_mul_inv]
      exact add_le_add (max_le hRate₀ hInf) hPad
    rw [abs_of_pos (hε n), abs_of_nonneg (Real.rpow_nonneg hn₀.le _)]
    exact hRate.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg (Nat.le_ceil p))) (by positivity))
  · obtain ⟨C,hC,hRates⟩ := rates 0
    filter_upwards [hRates] with n hn
    have hNonempty : (admissible n).Nonempty := ⟨_, by exact ⟨by positivity,hn⟩⟩
    have hlt : sInf (admissible n) < ε n :=
      (le_max_right _ _).trans_lt (lt_add_of_pos_right _ (hPadding n))
    obtain ⟨a,ha,haε⟩ := exists_lt_of_csInf_lt hNonempty hlt
    exact mono ha.2 haε.le

end QG.Scalar.Measurements.Stations
