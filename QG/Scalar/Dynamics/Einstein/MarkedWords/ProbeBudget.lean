import QG.Scalar.Dynamics.Einstein.MarkedWords.StoneChain

/-! Common Taylor orders for the two relative dyadic increases. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

private theorem probeBudget_index {j : ℕ} {a : ℝ} (ha : 0 < a) :
    (j : ℝ) * ((2 : ℝ)^j)^(-a) ≤ (a * Real.log 2)⁻¹ := by
  let rate := a * Real.log 2
  have hRate : 0 < rate := mul_pos ha (Real.log_pos (by norm_num))
  have hExp : ((2 : ℝ)^j)^(-a) = Real.exp (-(rate*(j : ℝ))) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
    dsimp only [rate]
    ring
  rw [hExp, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  calc
    (j : ℝ) = rate⁻¹ * (rate * (j : ℝ)) := by rw [← mul_assoc, inv_mul_cancel₀ hRate.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (inv_nonneg.mpr hRate.le)

/-- One fixed time subdivision pays for both cap increases at every
dyad. The order also leaves room for the absolute and dyadic error scales. -/
theorem probeDyad_budget {B M : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, ∀ T ≥ (1 : ℝ),
      let r := (2 : ℝ)^j
      let D := T*d
      let S := T*d^(17/20 : ℝ)
      ∃ n : ℕ, 0 < n ∧
        8 * |(m : ℝ)⁻¹| * (B*min D (r^(9/8 : ℝ)*S)) ≤ (n : ℝ) ∧
        d^(1/2 : ℝ)+(j : ℝ) ≤ (n : ℝ) ∧
        (n : ℝ)*(3*(M*r^(-(7/8) : ℝ))) ≤ r^(-(1/2) : ℝ)*D ∧
        (n : ℝ)*(3*(M*r^(-(7/4) : ℝ))) ≤ r^(-(1/2) : ℝ)*S := by
  have hB₀ := zero_lt_one.trans_le hB
  have hM₀ := zero_lt_one.trans_le hM
  obtain ⟨m, hm⟩ := exists_nat_ge (48*M*B)
  have hm₀ : (0 : ℝ) < m := (show 0 < 48*M*B by positivity).trans_le hm
  have hCoeff : 8 * |(m : ℝ)⁻¹| * B * (3*M) ≤ 1/2 := calc
    _ = (24*M*B)/(m : ℝ) := by rw [abs_of_nonneg (inv_nonneg.mpr hm₀.le)]; ring
    _ ≤ _ := (div_le_iff₀ hm₀).mpr (by linarith only [hm])
  let K := ((3/8 : ℝ) * Real.log 2)⁻¹
  have hK : 0 ≤ K := inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  refine ⟨m, Nat.cast_pos.mp hm₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7/20)).eventually_ge_atTop (6*M*(2+K))]
    with d hd hLarge j T hT r D S
  have hd₀ := zero_lt_one.trans_le hd
  have hT₀ := zero_lt_one.trans_le hT
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr₀ := zero_lt_one.trans_le hr
  let X := min D (r^(9/8 : ℝ)*S)
  let a := 8 * |(m : ℝ)⁻¹| * (B*X)
  let b := d^(1/2 : ℝ)+(j : ℝ)
  let n := Nat.ceil (a+b)
  have hD₀ : 0 ≤ D := mul_nonneg hT₀.le hd₀.le
  have hS₀ : 0 ≤ S := mul_nonneg hT₀.le (Real.rpow_nonneg hd₀.le _)
  have hX : 0 ≤ X := le_min hD₀ (mul_nonneg (Real.rpow_nonneg hr₀.le _) hS₀)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 < b := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hd₀ _) (Nat.cast_nonneg _)
  have hn := Nat.le_ceil (a+b)
  have hnA : a ≤ (n : ℝ) := (le_add_of_nonneg_right hb.le).trans hn
  have hnB : b ≤ (n : ℝ) := (le_add_of_nonneg_left ha).trans hn
  have hnUpper : (n : ℝ) ≤ a+(b+1) :=
    (Nat.ceil_lt_add_one (add_nonneg ha hb.le)).le.trans_eq (add_assoc _ _ _)
  let q₁ := r^(-(3/8) : ℝ)
  let q₂ := r^(-(5/4) : ℝ)
  have hq₁ : 0 ≤ q₁ := Real.rpow_nonneg hr₀.le _
  have hq₂ : 0 ≤ q₂ := Real.rpow_nonneg hr₀.le _
  have hq₁le : q₁ ≤ 1 := by
    rw [← Real.rpow_zero r]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hq₂le : q₂ ≤ q₁ := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hdHalf : 1 ≤ d^(1/2 : ℝ) := Real.one_le_rpow hd (by norm_num)
  have hCeilCost : (b+1)*(3*(M*q₁)) ≤ d^(17/20 : ℝ)/2 := calc
    _ = (3*M)*(d^(1/2 : ℝ)*q₁ + (j : ℝ)*q₁ + q₁) := by dsimp only [b]; ring
    _ ≤ (3*M)*(d^(1/2 : ℝ) + K + 1) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_of_le_one_right (Real.rpow_nonneg hd₀.le _) hq₁le)
        (probeBudget_index (j := j) (by norm_num : (0 : ℝ) < 3/8))) hq₁le) (by positivity)
    _ ≤ (3*M)*((2+K)*d^(1/2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hdHalf, mul_nonneg hK (sub_nonneg.mpr hdHalf)]
    _ = (6*M*(2+K))*d^(1/2 : ℝ)/2 := by ring
    _ ≤ d^(7/20 : ℝ)*d^(1/2 : ℝ)/2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hd₀.le _)) (by norm_num)
    _ = _ := by rw [← Real.rpow_add hd₀]; norm_num
  have hNormalized {q E : ℝ} (hq : 0 ≤ q) (hqle : q ≤ q₁)
      (hXq : X*q ≤ E) (hE : d^(17/20 : ℝ) ≤ E) :
      (n : ℝ)*(3*(M*q)) ≤ E := by
    have hMain : a*(3*(M*q)) ≤ E/2 := calc
      _ = (8 * |(m : ℝ)⁻¹| * B * (3*M)) * (X*q) := by dsimp only [a]; ring
      _ ≤ (1/2)*E := mul_le_mul hCoeff hXq (mul_nonneg hX hq) (by norm_num)
      _ = _ := by ring
    have hRest : (b+1)*(3*(M*q)) ≤ E/2 := calc
      _ ≤ (b+1)*(3*(M*q₁)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqle hM₀.le) (by norm_num))
        (by positivity)
      _ ≤ d^(17/20 : ℝ)/2 := hCeilCost
      _ ≤ _ := div_le_div_of_nonneg_right hE (by norm_num)
    calc
      _ ≤ (a+(b+1))*(3*(M*q)) := mul_le_mul_of_nonneg_right hnUpper (by positivity)
      _ = a*(3*(M*q))+(b+1)*(3*(M*q)) := add_mul _ _ _
      _ ≤ E/2+E/2 := add_le_add hMain hRest
      _ = _ := by ring
  have hXD : X*q₁ ≤ D := (mul_le_of_le_one_right hX hq₁le).trans (min_le_left ..)
  have hD : d^(17/20 : ℝ) ≤ D := (show d^(17/20 : ℝ) ≤ d from by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd
      (by norm_num : (17/20 : ℝ) ≤ 1)).trans (le_mul_of_one_le_left hd₀.le hT)
  have hXS : X*q₂ ≤ S := calc
    _ ≤ (r^(9/8 : ℝ)*S)*q₂ := mul_le_mul_of_nonneg_right (min_le_right ..) hq₂
    _ = r^(-(1/8) : ℝ)*S := by
      dsimp only [q₂]
      rw [mul_right_comm, ← Real.rpow_add hr₀, show (9/8 : ℝ) + -(5/4) = -(1/8) by norm_num]
    _ ≤ _ := mul_le_of_le_one_left hS₀ (by
      rw [← Real.rpow_zero r]
      exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num))
  have hS : d^(17/20 : ℝ) ≤ S := le_mul_of_one_le_left (Real.rpow_nonneg hd₀.le _) hT
  have hHalfNonneg := Real.rpow_nonneg hr₀.le (-(1/2) : ℝ)
  refine ⟨n, Nat.cast_pos.mp (hb.trans_le hnB), hnA, hnB, ?_, ?_⟩
  · calc
      _ = r^(-(1/2) : ℝ)*((n : ℝ)*(3*(M*q₁))) := by
        dsimp only [q₁]
        rw [show (-(7/8) : ℝ) = -(1/2) + -(3/8) by norm_num, Real.rpow_add hr₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hNormalized hq₁ le_rfl hXD hD) hHalfNonneg
  · calc
      _ = r^(-(1/2) : ℝ)*((n : ℝ)*(3*(M*q₂))) := by
        dsimp only [q₂]
        rw [show (-(7/4) : ℝ) = -(1/2) + -(5/4) by norm_num, Real.rpow_add hr₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hNormalized hq₂ hq₂le hXS hS) hHalfNonneg

end QG.Scalar.Dynamics.Radiation
