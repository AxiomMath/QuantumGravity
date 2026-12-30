import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Scalar domination for the cap used in the moving-weight estimate. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

private theorem movingPowerTail_symbol (m : ℕ) {L R e : ℝ}
    (hL : 1 ≤ L) (hR : 1 ≤ R) (hRange : R ≤ L^(901/1000 : ℝ)) (he : 0 ≤ e) :
    let q := 2000*m
    let d := L^(-96/1000 : ℝ)
    let a := (2*R)^m
    let b := a * (L/R)^q
    (1+L*e)^m ≤ a + b * min (e^q) (d^q) + (1+e)^(2*m)/L^(4*m) := by
  intro q d a b
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hd : 0 < d := Real.rpow_pos_of_pos hL₀ _
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hFull : 0 ≤ (1+e)^(2*m)/L^(4*m) := by positivity
  by_cases hLow : e ≤ d
  · rw [min_eq_left (pow_le_pow_left₀ he hLow q)]
    by_cases hBall : L*e ≤ R
    · have h : (1+L*e)^m ≤ a :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      exact h.trans ((le_add_of_nonneg_right (mul_nonneg hb (pow_nonneg he q))).trans
        (le_add_of_nonneg_right hFull))
    · have hLarge : R ≤ L*e := le_of_not_ge hBall
      have hx : 1 ≤ L/R*e := by
        rw [div_mul_eq_mul_div, one_le_div hR₀]
        exact hLarge
      have hmq : m ≤ q := by dsimp only [q]; omega
      calc
        _ ≤ (2*(L*e))^m := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = a * (L/R*e)^m := by
          dsimp only [a]
          rw [← mul_pow]
          congr 1
          field_simp
        _ ≤ a * (L/R*e)^q := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hmq) ha
        _ = b * e^q := by dsimp only [b]; rw [mul_pow, mul_assoc]
        _ ≤ _ := (le_add_of_nonneg_left ha).trans (le_add_of_nonneg_right hFull)
  · rw [min_eq_right (pow_le_pow_left₀ hd.le (le_of_not_ge hLow) q)]
    by_cases hFar : L^5 ≤ e
    · have hL₄ : L^4 ≤ e := (pow_le_pow_right₀ hL (by decide : 4 ≤ 5)).trans hFar
      have h : (1+L*e)*L^4 ≤ (1+e)^2 := calc
        _ = L^4+L^5*e := by ring
        _ ≤ e+e*e := add_le_add hL₄ (mul_le_mul_of_nonneg_right hFar he)
        _ ≤ _ := by nlinarith only [he]
      calc
        _ ≤ ((1+e)^2/L^4)^m :=
          pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mpr h) _
        _ = (1+e)^(2*m)/L^(4*m) := by rw [div_pow, pow_mul, pow_mul]
        _ ≤ _ := le_add_of_nonneg_left (add_nonneg ha (mul_nonneg hb (pow_nonneg hd.le q)))
    · have hScale : L^(3/1000 : ℝ) ≤ L/R*d := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR₀]
        calc
          _ ≤ L^(3/1000 : ℝ) * L^(901/1000 : ℝ) :=
            mul_le_mul_of_nonneg_left hRange (Real.rpow_nonneg hL₀.le _)
          _ = L^(904/1000 : ℝ) := by rw [← Real.rpow_add hL₀]; norm_num
          _ = L*d := by
            rw [show L = L^(1 : ℝ) from (Real.rpow_one _).symm, ← Real.rpow_add hL₀]
            norm_num [d]
      have hPower : L^(6*m) ≤ (L/R*d)^q := by
        calc
          _ = L^((6*m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ L^((3/1000 : ℝ) * (q : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le hL
            push_cast [q]
            linarith only [Nat.cast_nonneg (α := ℝ) m]
          _ = (L^(3/1000 : ℝ))^q := by rw [Real.rpow_mul hL₀.le, Real.rpow_natCast]
          _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hL₀.le _) hScale _
      have hMid : 1+L*e ≤ 2*L^6 := by
        have hLe := mul_le_mul_of_nonneg_left (le_of_not_ge hFar) hL₀.le
        change L*e ≤ L*L^5 at hLe
        rw [show L*L^5 = L^6 by ring] at hLe
        linarith only [hLe, one_le_pow₀ (n := 6) hL]
      calc
        _ ≤ (2*L^6)^m := pow_le_pow_left₀ (by positivity) hMid _
        _ = (2 : ℝ)^m * L^(6*m) := by rw [mul_pow, pow_mul]
        _ ≤ a * (L/R*d)^q := mul_le_mul
          (pow_le_pow_left₀ (by norm_num) (by linarith) _) hPower (by positivity) ha
        _ = b * d^q := by dsimp only [b]; rw [mul_pow, mul_assoc]
        _ ≤ _ := (le_add_of_nonneg_left ha).trans (le_add_of_nonneg_right hFull)

end QG.Scalar.Dynamics.Radiation
