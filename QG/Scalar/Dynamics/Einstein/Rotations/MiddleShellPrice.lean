import QG.Scalar.Dynamics.Einstein.Rotations.SecantScale

/-! The scalar radius gain for the middle shell. -/

namespace QG.Scalar.Dynamics.Einstein

set_option autoImplicit false

/-- The two local center prices give the smaller of the two reciprocal
radius factors in the polarized shell estimate. -/
theorem middle_shell_price (m : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0:ℝ), ∀ {L R u x y F G : ℝ},
      0 < L → 0 < R → 1 ≤ u → 0 ≤ x → 0 ≤ y → 0 ≤ F → 0 ≤ G →
      (1+6*L/R)^m*x ≤ L*(144*u)^m*F → (1+6*L/R)^2*y ≤ L*(144*u)^2*G →
      x ≤ L*(6*L/R)^(3/4:ℝ)*F → y ≤ L*(6*L/R)^(3/4:ℝ)*G →
      ((1+6*L/R)^m*(2+24*u*(R/L)))*(K*u^122/R*x*y) ≤
        C*u^(125+m)*min (L/R) (R/L)*L*F*G := by
  let C₁ := 26 * (7:ℝ)^m * K * (6:ℝ)^(3/2:ℝ)
  let C₂ := 26 * K * (144:ℝ)^m * (144:ℝ)^2
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro L R u x y F G hL hR hu hx hy hF hG hxHigh hyHigh hxLow hyLow
  let a := L/R
  let b := R/L
  have ha : 0 < a := div_pos hL hR
  have hb : 0 < b := div_pos hR hL
  have hu₀ := zero_lt_one.trans_le hu
  have hab : a*b = 1 := by dsimp only [a, b]; field_simp
  have hRatio : 6*L/R = 6*a := by dsimp only [a]; ring
  rw [hRatio] at hxHigh hyHigh hxLow hyLow ⊢
  change ((1+6*a)^m*(2+24*u*b))*(K*u^122/R*x*y) ≤ _
  by_cases ha₁ : a ≤ 1
  · have hLR : L ≤ R := (div_le_one hR).mp ha₁
    have hb₁ : 1 ≤ b := (one_le_div hL).mpr hLR
    have hMin : min (L/R) (R/L) = a := min_eq_left (ha₁.trans hb₁)
    rw [hMin]
    have hWeight : (1+6*a)^m ≤ (7:ℝ)^m :=
      pow_le_pow_left₀ (by positivity) (by linarith only [ha₁]) m
    have hFactor : 2+24*u*b ≤ 26*u*b := by
      rw [mul_assoc (24:ℝ), mul_assoc (26:ℝ)]
      linarith only [one_le_mul_of_one_le_of_one_le hu hb₁]
    have hPower : (6*a)^(3/4:ℝ) * (6*a)^(3/4:ℝ) ≤ (6:ℝ)^(3/2:ℝ) * a := by
      rw [← Real.rpow_add (by positivity : 0 < 6*a), show (3/4:ℝ) + 3/4 = 3/2 by norm_num,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 6) ha.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one ha.le ha₁ (by norm_num)) (by positivity)
    have hProduct : x*y ≤ L*L*((6:ℝ)^(3/2:ℝ)*a)*F*G := calc
      _ ≤ (L*(6*a)^(3/4:ℝ)*F) * (L*(6*a)^(3/4:ℝ)*G) :=
        mul_le_mul hxLow hyLow hy (by positivity)
      _ = L*L*((6*a)^(3/4:ℝ) * (6*a)^(3/4:ℝ))*F*G := by ring
      _ ≤ _ := by gcongr
    have hRaise : u^123 ≤ u^(125+m) := pow_le_pow_right₀ hu (by omega)
    calc
      _ = ((1+6*a)^m*(2+24*u*b))*(K*u^122/R*(x*y)) := by ring
      _ ≤ ((7:ℝ)^m*(26*u*b))*(K*u^122/R*(L*L*((6:ℝ)^(3/2:ℝ)*a)*F*G)) := by gcongr
      _ = C₁ * u^123 * (a*b) * a * L * F * G := by dsimp only [C₁, a]; ring
      _ = C₁ * u^123 * a * L * F * G := by rw [hab, mul_one]
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have ha₂ : 1 ≤ a := (lt_of_not_ge ha₁).le
    have hRL : R ≤ L := (one_le_div hR).mp ha₂
    have hb₁ : b ≤ 1 := (div_le_one hL).mpr hRL
    have hMin : min (L/R) (R/L) = b := min_eq_right (hb₁.trans ha₂)
    rw [hMin]
    have hFactor : 2+24*u*b ≤ 26*u := by
      linarith only [hu, mul_le_of_le_one_right (show 0 ≤ 24*u by positivity) hb₁]
    have hWeight : 1 ≤ (1+6*a)*b := by
      rw [add_mul, one_mul, mul_assoc, hab, mul_one]
      linarith only [hb.le]
    have hyDrop : y ≤ b^2*(L*(144*u)^2*G) := calc
      _ ≤ ((1+6*a)*b)^2*y := le_mul_of_one_le_left hy (one_le_pow₀ hWeight)
      _ = b^2*((1+6*a)^2*y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hyHigh (sq_nonneg b)
    have hUPow : u^122 * u^m * u^2 * u = u^(125+m) := by
      rw [show 125+m = 122+m+2+1 by omega, pow_add, pow_add, pow_add, pow_one]
    calc
      _ = (2+24*u*b)*(K*u^122/R)*((1+6*a)^m*x)*y := by ring
      _ ≤ (26*u)*(K*u^122/R)*(L*(144*u)^m*F)*(b^2*(L*(144*u)^2*G)) := by gcongr
      _ = C₂ * (u^122 * u^m * u^2 * u) * (a*b) * b * L * F * G := by
        rw [mul_pow, mul_pow]
        dsimp only [C₂, a]
        ring
      _ = C₂ * u^(125+m) * b * L * F * G := by rw [hUPow, hab, mul_one]
      _ ≤ _ := by gcongr; exact le_max_right _ _

end QG.Scalar.Dynamics.Einstein
