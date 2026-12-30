import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates

/-! Converting the register and impulse bounds into the ideal chord scales. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {N : ℕ}

theorem pilot_ideal_growth_inv (α : ℝ) : (pilotDecay N (-α))⁻¹ = pilotDecay N α := by
  simp only [pilotDecay, neg_neg, Real.rpow_neg (Nat.cast_nonneg N)]

private theorem pilot_ideal_decay_sqrt (α : ℝ) :
    Real.sqrt (pilotDecay N α) = pilotDecay N (α/2) := by
  unfold pilotDecay
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  ring

private theorem pilot_ideal_register_scales (hN : 0 < N) (α : ℝ) {A n : ℝ} (hA : 0 < A)
    (hn : A * pilotDecay N (-α) ≤ n) :
    n⁻¹ ≤ A⁻¹ * pilotDecay N α ∧
      (Real.sqrt n)⁻¹ ≤ (Real.sqrt A)⁻¹ * pilotDecay N (α/2) := by
  have hpos := mul_pos hA (pilotDecay_pos hN (-α))
  constructor
  · calc
      _ ≤ (A * pilotDecay N (-α))⁻¹ := inv_anti₀ hpos hn
      _ = _ := by rw [mul_inv, pilot_ideal_growth_inv]
  · calc
      _ ≤ (Real.sqrt (A * pilotDecay N (-α)))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hn)
      _ = _ := by rw [Real.sqrt_mul hA.le, mul_inv, pilot_ideal_decay_sqrt, neg_div,
        pilot_ideal_growth_inv]

/-- The rim's actual divisor and register lower bounds give the single-arm
divided chord scale (N^{-23/8}). -/
theorem pilot_ideal_rim_scale (hN : 0 < N) {A δ K n div impulse : ℝ}
    (hA : 0 < A) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hn : A * pilotDecay N (-(35/12)) ≤ n)
    (hDiv : δ * pilotDecay N (1/24) ≤ div) (hImp : impulse ≤ K * pilotDecay N 2) :
    (n⁻¹ + impulse / Real.sqrt n) / div ≤
      ((A⁻¹ + K * (Real.sqrt A)⁻¹) / δ) * pilotDecay N (23/8) := by
  obtain ⟨hRead, hSqrt⟩ := pilot_ideal_register_scales hN (35/12) hA hn
  norm_num at hSqrt
  have hNum : n⁻¹ + impulse / Real.sqrt n ≤
      A⁻¹ * pilotDecay N (35/12) + (K * (Real.sqrt A)⁻¹) * pilotDecay N (83/24) := by
    refine add_le_add hRead ?_
    rw [div_eq_mul_inv]
    calc
      _ ≤ (K * pilotDecay N 2) * ((Real.sqrt A)⁻¹ * pilotDecay N (35/24)) :=
        mul_le_mul hImp hSqrt (by positivity) (mul_nonneg hK (pilotDecay_pos hN _).le)
      _ = _ := by
        rw [mul_mul_mul_comm, pilotDecay_mul hN]
        norm_num
  have hδ' := mul_pos hδ (pilotDecay_pos hN (1/24))
  calc
    _ ≤ (A⁻¹ * pilotDecay N (35/12) + (K * (Real.sqrt A)⁻¹) * pilotDecay N (83/24)) /
        (δ * pilotDecay N (1/24)) := by
      refine (div_le_div_of_nonneg_right hNum (hδ'.le.trans hDiv)).trans ?_
      exact div_le_div_of_nonneg_left
        (by positivity [pilotDecay_pos hN (35/12), pilotDecay_pos hN (83/24)]) hδ' hDiv
    _ = (A⁻¹ / δ) * pilotDecay N (23/8) +
        ((K * (Real.sqrt A)⁻¹) / δ) * pilotDecay N (41/12) := by
      rw [add_div, mul_div_mul_comm, mul_div_mul_comm, pilotDecay_div hN, pilotDecay_div hN]
      norm_num
    _ ≤ _ := by
      rw [add_div, add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pilotDecay_antitone hN (α := 23/8) (β := 41/12) (by norm_num)) (by positivity))

/-- The grazing scale before dividing by the fitted secant. Its two
terms share the secant growth factor (N^{9/4}). -/
theorem pilot_ideal_grazing_scale (hN : 0 < N) {A K n impulse err : ℝ}
    (hA : 0 < A) (hK : 0 ≤ K) (hErr : 0 ≤ err)
    (hn : A * pilotDecay N (-(7/4)) ≤ n)
    (hImp : impulse ≤ K * (pilotDecay N (-(9/4)) * err + pilotDecay N 2)) :
    n⁻¹ + impulse / Real.sqrt n ≤
      (A⁻¹ + K * (Real.sqrt A)⁻¹) *
        (pilotDecay N (-(9/4)) * (pilotDecay N 4 + pilotDecay N (7/8) * err)) := by
  obtain ⟨hRead, hSqrt⟩ := pilot_ideal_register_scales hN (7/4) hA hn
  norm_num at hSqrt
  let g := pilotDecay N (-(9/4))
  let s := (Real.sqrt A)⁻¹
  have hg := (pilotDecay_pos hN (-(9/4))).le
  have hImp' : impulse / Real.sqrt n ≤
      (K * s) * (pilotDecay N (7/4) + g * pilotDecay N (7/8) * err) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (K * (g * err + pilotDecay N 2)) * (s * pilotDecay N (7/8)) :=
        mul_le_mul hImp hSqrt (by positivity)
          (mul_nonneg hK (add_nonneg (mul_nonneg hg hErr) (pilotDecay_pos hN _).le))
      _ = (K * s) * (pilotDecay N (23/8) + g * pilotDecay N (7/8) * err) := by
        rw [show pilotDecay N (23/8) = pilotDecay N 2 * pilotDecay N (7/8) by
          rw [pilotDecay_mul hN]; norm_num]
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (add_le_add
          (pilotDecay_antitone hN (α := 7/4) (β := 23/8) (by norm_num)) le_rfl) (by positivity)
  have hGrowth : g * pilotDecay N 4 = pilotDecay N (7/4) := by
    dsimp only [g]
    rw [pilotDecay_mul hN]
    norm_num
  calc
    _ ≤ A⁻¹ * pilotDecay N (7/4) +
        (K * s) * (pilotDecay N (7/4) + g * pilotDecay N (7/8) * err) := add_le_add hRead hImp'
    _ ≤ A⁻¹ * (pilotDecay N (7/4) + g * pilotDecay N (7/8) * err) +
        (K * s) * (pilotDecay N (7/4) + g * pilotDecay N (7/8) * err) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg hg (pilotDecay_pos hN _).le) hErr)) (by positivity)) le_rfl
    _ = _ := by
      rw [← add_mul]
      change _ = (A⁻¹ + K * s) * (g * (pilotDecay N 4 + pilotDecay N (7/8) * err))
      rw [mul_add g, hGrowth, ← mul_assoc g]

end QG.Scalar.Measurements.Stations
