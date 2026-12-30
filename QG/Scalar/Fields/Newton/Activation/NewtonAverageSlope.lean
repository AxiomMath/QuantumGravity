import QG.Scalar.Fields.Newton.Activation.NewtonMassSlope

/-! The normalized average in the smooth angular multiplier. -/

noncomputable section

namespace QG.Scalar.Fields

open private softAngle softDenominator softDenominator_spec
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false

/-- The angle read is Lipschitz in its numerator and energy denominator,
with the denominator variation charged at the reference numerator. -/
theorem newton_average_slope {a : ℝ} (ha : 0 < a) :
    ∃ K ≥ (0 : ℝ), ∀ N V n v : ℝ, 0 ≤ V → 0 ≤ v →
      |Real.sin (softAngle (N / softDenominator a V)) -
        Real.sin (softAngle (n / softDenominator a v))| ≤
        K * (1 + |n|) * (|N - n| + |V - v|) := by
  obtain ⟨M, hM, hT⟩ := newton_transition_slope
  let d : ℝ := a / 32
  let D := softDenominator a
  let B := 1 / d + (1 + M) / (d * d)
  have hd : 0 < d := by dsimp [d]; positivity
  have hAngle (s t : ℝ) :
      |Real.sin (softAngle s) - Real.sin (softAngle t)| ≤ (Real.pi / 2) * (M * 2) * |s - t| := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    unfold softAngle
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := hT (2 * s - 1 / 2) (2 * t - 1 / 2)
    rw [show (2 * s - 1 / 2) - (2 * t - 1 / 2) = 2 * (s - t) by ring, abs_mul,
      abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), ← mul_assoc] at h
    exact h
  have hD (V v : ℝ) : |D V - D v| ≤ (1 + M) * |V - v| := by
    have h := hT (16 * V / a - 1) (16 * v / a - 1)
    rw [show (16 * V / a - 1) - (16 * v / a - 1) = 16 * (V - v) / a by ring,
      abs_div, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (16 : ℝ)), abs_of_pos ha] at h
    have hEq : D V - D v = (V - v) + (a / 16) *
        (Real.smoothTransition (16 * v / a - 1) - Real.smoothTransition (16 * V / a - 1)) := by
      simp only [D, softDenominator]
      ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / 16),
      abs_sub_comm (Real.smoothTransition (16 * v / a - 1))]
    calc
      |V - v| + a / 16 * |Real.smoothTransition (16 * V / a - 1) -
          Real.smoothTransition (16 * v / a - 1)| ≤
          |V - v| + a / 16 * (M * (16 * |V - v| / a)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a / 16))
      _ = _ := by field_simp
  refine ⟨(Real.pi / 2) * (M * 2) * B, by positivity, ?_⟩
  intro N V n v hV hv
  have hVd : d ≤ D V := (le_max_right V d).trans (softDenominator_spec ha hV).1
  have hvd : d ≤ D v := (le_max_right v d).trans (softDenominator_spec ha hv).1
  have hVpos := hd.trans_le hVd
  have hvpos := hd.trans_le hvd
  have hdprod : d * d ≤ D V * D v := mul_le_mul hVd hvd hd.le hVpos.le
  let R := (1 + |n|) * (|N - n| + |V - v|)
  have hNR : |N - n| ≤ R := by
    exact (le_add_of_nonneg_right (abs_nonneg (V - v))).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (abs_nonneg n)))
  have hvR : |n| * |V - v| ≤ R := by
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_left (abs_nonneg (N - n))) (abs_nonneg _) (by positivity)
  have hRatio : |N / D V - n / D v| ≤ B * R := by
    have hEq : N / D V - n / D v =
        (N - n) / D V + n * ((D v - D V) / (D V * D v)) := by
      field_simp [hVpos.ne', hvpos.ne']
      ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hVpos, abs_mul, abs_div, abs_of_pos (mul_pos hVpos hvpos),
      abs_sub_comm (D v)]
    calc
      |N - n| / D V + |n| * (|D V - D v| / (D V * D v)) ≤
          |N - n| / d + |n| * (((1 + M) * |V - v|) / (d * d)) :=
        add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hd hVd)
          (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (hD V v)
            (mul_pos hd hd) hdprod) (abs_nonneg _))
      _ = (1 / d) * |N - n| + ((1 + M) / (d * d)) * (|n| * |V - v|) := by ring
      _ ≤ (1 / d) * R + ((1 + M) / (d * d)) * R :=
        add_le_add (mul_le_mul_of_nonneg_left hNR (by positivity))
          (mul_le_mul_of_nonneg_left hvR (by positivity))
      _ = B * R := by rw [← add_mul]
  calc
    _ ≤ (Real.pi / 2) * (M * 2) * |N / D V - n / D v| := hAngle _ _
    _ ≤ (Real.pi / 2) * (M * 2) * (B * R) :=
      mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = _ := by dsimp [R]; ring

end QG.Scalar.Fields
