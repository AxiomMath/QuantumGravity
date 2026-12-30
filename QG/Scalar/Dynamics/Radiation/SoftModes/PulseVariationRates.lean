import QG.Scalar.Dynamics.Radiation.SoftModes.PulseVariationWord

/-! Use the same uniform error at one auxiliary strength and at each
strength above the threshold for the spectral doubling argument. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {G J : ℝ → ℝ}

theorem pulse_variation_auxiliary_rates
    (hG : subpower atTop id G 0) (hJ : subpower atTop id J 0) :
    ∀ᶠ L : ℝ in atTop, let t := L^(-(8:ℝ))
      L*t^2 ≤ 1 ∧ |L*t| ≤ 1 ∧ G L ≤ L ∧
        J L * (t^2 + L^(-(24:ℝ)) + |t| * L^(-(2:ℝ))) ≤ L^(-(1:ℝ))*|t| := by
  filter_upwards [eventually_ge_atTop (1:ℝ),hG 1 one_pos,
    (radialSubpower_mul (radialSubpower_const 3) hJ) 1 one_pos] with L hL hG hJ
  simp only [zero_add, id_eq, Real.rpow_one] at hG hJ
  intro t
  have hl := zero_lt_one.trans_le hL
  have ht : 0 < t := Real.rpow_pos_of_pos hl _
  have ht₂ : t^2 = L^(-(16:ℝ)) := by
    dsimp only [t]
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hl.le]
    norm_num
  have hAux : t*L^(-(2:ℝ)) = L^(-(10:ℝ)) := by
    dsimp only [t]
    rw [← Real.rpow_add hl]
    norm_num
  rw [abs_of_pos (mul_pos hl ht),abs_of_pos ht,ht₂,hAux]
  refine ⟨?_,?_,(le_abs_self _).trans hG,?_⟩
  · simpa only [Real.rpow_add hl,Real.rpow_one] using
      (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num : (1:ℝ) + -16 ≤ 0))
  · exact (show L * t = L^((1:ℝ) + -8) by rw [Real.rpow_add hl,Real.rpow_one]).le.trans
      (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))
  have h₁ : L^(-(16:ℝ)) ≤ L^(-(10:ℝ)) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h₂ : L^(-(24:ℝ)) ≤ L^(-(10:ℝ)) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  calc
    _ ≤ L / 3 * (3 * L^(-(10:ℝ))) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · linarith [(le_abs_self _).trans hJ]
      · linarith
    _ = L^((1:ℝ) + -10) := by rw [Real.rpow_add hl,Real.rpow_one]; ring
    _ = _ := by dsimp only [t]; rw [← Real.rpow_add hl]; norm_num

private theorem pulse_floor {L b : ℝ} (hL : 2 ≤ L) (hb : L*b^2 ≤ 1)
    (hRange : L^(-(2*(7/2:ℝ)+3)) ≤ |b| + |L*b^2|) :
    L^(-(24:ℝ)) ≤ |b| * L^(-(2:ℝ)) := by
  have h₁ : 1 ≤ L := by linarith
  have hl := zero_lt_one.trans_le h₁
  have hb₁ : |b| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
    rw [sq_abs,one_pow]
    exact (le_mul_of_one_le_left (sq_nonneg _) h₁).trans hb)
  have hUpper : |b| + |L*b^2| ≤ 2*L*|b| := by
    rw [abs_of_nonneg (by positivity : 0 ≤ L*b^2),← sq_abs b,pow_two]
    have h := mul_le_of_le_one_right (abs_nonneg b) hb₁
    linarith only [mul_le_mul_of_nonneg_left h hl.le,le_mul_of_one_le_left (abs_nonneg b) h₁]
  have hLower : 2*L*L^(-(22:ℝ)) ≤ 2*L*|b| := by
    calc
      _ ≤ L*L*L^(-(22:ℝ)) := by gcongr
      _ = L^(((1:ℝ)+1) + -22) := by rw [Real.rpow_add hl,Real.rpow_add hl,Real.rpow_one]
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num :
        ((1:ℝ)+1) + -22 ≤ -(2*(7/2:ℝ)+3))).trans (hRange.trans hUpper)
  calc
    _ = L^(-(22:ℝ)) * L^(-(2:ℝ)) := by rw [← Real.rpow_add hl]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_iff_right₀ (by positivity)).mp hLower)
      (by positivity)

theorem pulse_variation_moderate_rates (hJ : subpower atTop id J 0) :
    ∀ᶠ L : ℝ in atTop, ∀ {b : ℝ}, L*b^2 ≤ 1 →
      L^(-(2*(7/2:ℝ)+3)) ≤ |b| + |L*b^2| →
      J L*(b^2+L^(-(24:ℝ))+|b| * L^(-(2:ℝ))) + |b| * L^(-(1/3:ℝ)) ≤
        L^(1/8:ℝ)*b^2/2 + |b| * L^(-(1/4:ℝ)) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (radialSubpower_mul (radialSubpower_const 2) hJ) (1/8) (by norm_num),
    (tendsto_rpow_atTop (by norm_num : 0 < (1/12:ℝ))).eventually_ge_atTop 2] with L hL hJ hGap
  intro b hb hr
  have h₁ : 1 ≤ L := by linarith
  have hl := zero_lt_one.trans_le h₁
  simp only [zero_add,id_eq] at hJ
  have hFloor := pulse_floor hL hb hr
  have h₀ : L^(1/8:ℝ)*L^(-(2:ℝ)) ≤ L^(-(1/3:ℝ)) := by
    rw [← Real.rpow_add hl]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
  have h₂ : 2*L^(-(1/3:ℝ)) ≤ L^(-(1/4:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hGap (by positivity : 0 ≤ L^(-(1/3:ℝ)))).trans_eq ?_
    rw [← Real.rpow_add hl]
    norm_num
  have hR : J L * (b^2+L^(-(24:ℝ))+|b| * L^(-(2:ℝ))) ≤
      L^(1/8:ℝ)/2 * (b^2 + 2*(|b| * L^(-(2:ℝ)))) := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · linarith [(le_abs_self _).trans hJ]
    · linarith only [hFloor]
  linarith only [hR,mul_le_mul_of_nonneg_left h₀ (abs_nonneg b),
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg b)]

end QG.Scalar.Dynamics.Radiation
