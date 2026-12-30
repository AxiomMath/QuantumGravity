import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomial bounds for the propagated graph constants of the Newton turn. -/

open Filter

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- The entry, middle and reverse graph constants fit their respective bounds
uniformly over the three propagated factors. -/
theorem newton_turn_prices {p η : ℝ} (hp : 17 ≤ p) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
      a ≤ L^(1/64:ℝ) → b ≤ L^(1/64:ℝ) → c ≤ L^(1/64:ℝ) →
      let θ := 1/(64*p)
      let R := L^(1/(16*p))
      let D := (1+L^θ)^p*a
      let K := (1+R)^p*b
      D ≤ L^(1/4:ℝ) ∧ D ≤ (η/2)*(1+R)^p ∧
        K ≤ min (L/4) (L^(1/4:ℝ)) ∧ K*c ≤ L^(1/4:ℝ) := by
  have hp₀ : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hGrowth := tendsto_rpow_atTop (show (0:ℝ) < 1/64 by norm_num)
  have hQuarter := tendsto_rpow_atTop (show (0:ℝ) < 3/4 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), hGrowth.eventually_ge_atTop (2^p),
    hGrowth.eventually_ge_atTop (2/η), hQuarter.eventually_ge_atTop 4]
    with L hL hTwo hBudget hFour
  intro a b c _ _ hc₀ ha hb hc θ R D K
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hPrice (s x : ℝ) (hs : 0 ≤ s) (hx : x ≤ L^(1/64:ℝ)) :
      (1+L^s)^p*x ≤ L^(1/32+s*p) := calc
    _ ≤ (1+L^s)^p * L^(1/64:ℝ) :=
      mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg (by positivity) _)
    _ ≤ (2 * L^s)^p * L^(1/64:ℝ) := by
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ hp₀.le) (by positivity)
      linarith only [Real.one_le_rpow hL hs]
    _ = 2^p * L^(s*p) * L^(1/64:ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hL₀.le _),
        ← Real.rpow_mul hL₀.le]
    _ ≤ L^(1/64:ℝ) * L^(s*p) * L^(1/64:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTwo (by positivity)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
      congr 1
      ring
  have hθp : θ*p = (1/64:ℝ) := by
    dsimp only [θ]
    field_simp [hp₀.ne']
  have hRp : (1/(16*p))*p = (1/16:ℝ) := by
    field_simp [hp₀.ne']
  have hD : D ≤ L^(3/64:ℝ) := by
    simpa only [hθp, show (1/32:ℝ)+1/64 = 3/64 by norm_num]
      using hPrice θ a (by dsimp only [θ]; positivity) ha
  have hK : K ≤ L^(3/32:ℝ) := by
    simpa only [hRp, show (1/32:ℝ)+1/16 = 3/32 by norm_num]
      using hPrice (1/(16*p)) b (by positivity) hb
  have hEntry : L^(3/64:ℝ) ≤ (η/2)*(1+R)^p := calc
    _ ≤ ((η/2)*L^(1/64:ℝ)) * L^(3/64:ℝ) := by
      have hScale : 1 ≤ (η/2)*L^(1/64:ℝ) := by
        have h := (div_le_iff₀ hη).mp hBudget
        nlinarith only [h]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hScale (Real.rpow_nonneg hL₀.le _)
    _ = (η/2) * L^(1/16:ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hL₀]
      norm_num
    _ = (η/2) * R^p := by
      rw [← hRp, Real.rpow_mul hL₀.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.rpow_nonneg hL₀.le _) (by linarith) hp₀.le) (by positivity)
  have hKQuarter := hK.trans (Real.rpow_le_rpow_of_exponent_le hL (show (3/32:ℝ) ≤ 1/4 by norm_num))
  have hQuarterLinear : L^(1/4:ℝ) ≤ L/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    calc
      _ ≤ L^(1/4:ℝ) * L^(3/4:ℝ) := mul_le_mul_of_nonneg_left hFour (by positivity)
      _ = L := by rw [← Real.rpow_add hL₀]; norm_num
  refine ⟨hD.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)), hD.trans hEntry,
    le_min (hKQuarter.trans hQuarterLinear) hKQuarter, ?_⟩
  calc
    K*c ≤ L^(3/32:ℝ) * c := mul_le_mul_of_nonneg_right hK hc₀.le
    _ ≤ L^(3/32:ℝ) * L^(1/64:ℝ) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = L^(7/64:ℝ) := by rw [← Real.rpow_add hL₀]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

end QG.Scalar.Laboratory
