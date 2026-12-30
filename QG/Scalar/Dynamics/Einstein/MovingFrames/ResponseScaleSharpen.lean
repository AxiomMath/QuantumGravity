import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn

/-! Removing a fixed polynomial loss from normalized energy graphs. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale} {p : ℕ → ℝ} {u : ℕ → H.E}

private theorem scale_column_halve_loss {q : ℝ}
    (h : ScaleColumn E s (fun n => (s.L n)^q * p n) u) (hE : E.nonnegative)
    (hp : ∀ᶠ n in atTop, 0 ≤ p n)
    (hn : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ‖u n‖ ≤ (s.L n)^ε * p n) :
    ScaleColumn E s (fun n => (s.L n)^(q/2) * p n) u := by
  constructor
  · filter_upwards [hp, s.range] with n hp hr
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hr.1.trans hr.2)) _) hp
  intro m ε hε
  obtain ⟨C, hC, hTop⟩ := h.2 (2*m) ε hε
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hTop, hn ε hε, hp, s.range] with n hTop hNorm hp hr j hj
  let l := s.L n
  have hl : 1 ≤ l := hr.1.trans hr.2
  have hl₀ := zero_lt_one.trans_le hl
  have hR₀ := zero_le_one.trans hr.1
  obtain ⟨y, hy, hyNorm⟩ := hTop (2*j) (Nat.mul_le_mul_left 2 hj)
  have hZero : Graph (E.power 0) (u n) (u n) := (powerZero E _ _).mpr rfl
  obtain ⟨z, hz, hzNorm⟩ := powerMidpoint hE (Nat.cast_nonneg (α := ℝ) (2*j)) hZero hy
  rw [show (0+((2*j : ℕ) : ℝ))/2 = (j : ℝ) by push_cast; ring] at hz
  refine ⟨z, hz, (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp ?_⟩
  have hPower : l^ε * l^ε * l^q = (l^ε * l^(q/2))^2 := by
    rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀, ← Real.rpow_add hl₀,
      ← Real.rpow_mul_natCast hl₀.le]
    congr 1
    push_cast
    ring
  calc
    ‖z‖^2 ≤ ‖u n‖ * ‖y‖ := hzNorm
    _ ≤ (l^ε * p n) * ((s.R n)^(2*j) * (C*l^ε * (l^q * p n))) :=
      mul_le_mul hNorm hyNorm (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hl₀.le _) hp)
    _ = ((s.R n)^j)^2 * C * (l^ε * l^ε * l^q) * (p n)^2 := by
      rw [mul_comm (2 : ℕ) j, pow_mul]
      ring
    _ = _ := by
      change _ = ((s.R n)^j * (Real.sqrt C * l^ε * (l^(q/2) * p n)))^2
      rw [hPower]
      simp only [mul_pow, Real.sq_sqrt hC]
      ring

/-- A sharp Hilbert norm bound removes a fixed polynomial loss from all
energy graph orders while preserving their incident-radius powers. -/
theorem ScaleColumn.sharpen {k : ℕ} (h : ScaleColumn E s (fun n => (s.L n)^k * p n) u)
    (hE : E.nonnegative) (hp : ∀ᶠ n in atTop, 0 ≤ p n)
    (hn : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ‖u n‖ ≤ (s.L n)^ε * p n) :
    ScaleColumn E s p u := by
  have hIter (i : ℕ) :
      ScaleColumn E s (fun n => (s.L n)^((k : ℝ)/(2 : ℝ)^i) * p n) u := by
    induction i with
    | zero => simpa only [pow_zero, div_one, Real.rpow_natCast] using h
    | succ i ih =>
      simpa only [pow_succ, div_div] using scale_column_halve_loss ih hE hp hn
  refine ⟨hp, fun m ε hε => ?_⟩
  have hGrow : Tendsto (fun i : ℕ => (2 : ℝ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨i, hi⟩ := (hGrow.eventually_ge_atTop ((k : ℝ)/(ε/2))).exists
  have hLoss : (k : ℝ)/(2 : ℝ)^i ≤ ε/2 :=
    (div_le_iff₀ (by positivity)).mpr
      (((div_le_iff₀ (half_pos hε)).mp hi).trans_eq (mul_comm _ _))
  obtain ⟨C, hC, hGraph⟩ := (hIter i).2 m (ε/2) (half_pos hε)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hGraph, hp, s.range] with n hGraph hp hr j hj
  let l := s.L n
  have hl : 1 ≤ l := hr.1.trans hr.2
  have hl₀ := zero_lt_one.trans_le hl
  apply bound_enlarge (hGraph j hj)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hr.1) _)
  calc
    _ = C * (l^(ε/2) * l^((k : ℝ)/(2 : ℝ)^i)) * p n := by ring
    _ = C * l^(ε/2 + (k : ℝ)/(2 : ℝ)^i) * p n := by rw [← Real.rpow_add hl₀]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hLoss])) hC) hp

end QG.Scalar.Fields
