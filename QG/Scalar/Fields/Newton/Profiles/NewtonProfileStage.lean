import QG.Scalar.Fields.Newton.Profiles.NewtonColourFamily

/-! Radius and stage bounds for the retained Newton profile shells. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Scattering

set_option autoImplicit false

/-- The retained radius is large enough for the free-energy cap, and a
radius through the thirty-second power of the displacement scale has
subpower stage. Both bounds are uniform in the retained dyad. -/
theorem newton_profile_stage {c : Constants} {b η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} (w : SplittingWindows N c) (z : Bool)
      {j i : ℕ} {d : ℝ}, b*L ≤ d → d/8 ≤ c.mass*r j →
        newtonRawKeep w.d z j i → r (w.d+i) ≤ L^32 →
        L^(3/5:ℝ) ≤ r (w.d+i) ∧ 2 ≤ w.J i ∧ w.J i ≤ L^η := by
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually_ge_atTop (8*c.mass/b),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (2*(1+Real.log 2)),
    (isLittleO_log_rpow_atTop hη).bound (by norm_num : (0:ℝ) < 1/64)]
    with L hL hRadial hConstant hLog N w z j i d hd hVisible hKeep hCap
  have hL₀ := zero_lt_one.trans_le hL
  have hr : L^(9/10:ℝ) ≤ r j := by
    apply (mul_le_mul_iff_right₀ (show 0 < 8*c.mass by positivity)).mp
    calc
      (8*c.mass)*L^(9/10:ℝ) ≤ (b*L^(1/10:ℝ))*L^(9/10:ℝ) :=
        mul_le_mul_of_nonneg_right (by simpa only [mul_comm b] using (div_le_iff₀ hb).mp hRadial)
          (Real.rpow_nonneg hL₀.le _)
      _ = b*L := by rw [mul_assoc, ← Real.rpow_add hL₀]; norm_num
      _ ≤ d := hd
      _ ≤ (c.mass*r j)*8 := (div_le_iff₀ (by norm_num : (0:ℝ) < 8)).mp hVisible
      _ = (8*c.mass)*r j := by ring
  have hs : L^(3/5:ℝ) ≤ r (w.d+i) := by
    calc
      L^(3/5:ℝ) = (L^(9/10:ℝ))^(2/3:ℝ) := by rw [← Real.rpow_mul hL₀.le]; norm_num
      _ ≤ (r j)^(2/3:ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hL₀.le _) hr (by norm_num)
      _ ≤ r (w.d+i) := hKeep.2
  have hStage : w.J i ≤ 1+Real.log (1+r (w.d+i)) := (w.stage i).2
  have hPos : 0 < 1+r (w.d+i) := by unfold r; positivity
  have hLogShell := Real.log_le_log hPos
    (show 1+r (w.d+i) ≤ 2*L^32 by linarith [one_le_pow₀ (n := 32) hL])
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero _ hL₀.ne'), Real.log_pow, Nat.cast_ofNat] at hLogShell
  have hLogL : Real.log L ≤ (1/64:ℝ)*L^η := by
    change ‖Real.log L‖ ≤ (1/64:ℝ)*‖L^η‖ at hLog
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _)] at hLog
    exact (le_abs_self _).trans hLog
  exact ⟨hs, (by norm_num : (2:ℝ) ≤ 3).trans (w.stage i).1, by linarith⟩

/-- A visible radius bounded by a fixed multiple of the displacement scale
lies in the sharp comparison range after taking its twentieth power. -/
theorem newton_profile_visible_radius_cap (c : Constants) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {j : ℕ} {d : ℝ}, d ≤ A*L → c.mass*r j ≤ 8*d →
      (r j)^20 ≤ L^32 := by
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/5)).eventually_ge_atTop (8*A/c.mass)]
    with L hL hGrowth j d hd hRadius
  have hL₀ := zero_lt_one.trans_le hL
  have hr : r j ≤ L^(8/5:ℝ) := by
    calc
      r j ≤ (8*A/c.mass)*L := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hMass, mul_comm (r j)]
        calc
          _ ≤ 8*d := hRadius
          _ ≤ 8*(A*L) := mul_le_mul_of_nonneg_left hd (by norm_num)
          _ = _ := by ring
      _ ≤ L^(3/5:ℝ)*L := mul_le_mul_of_nonneg_right hGrowth hL₀.le
      _ = L^(8/5:ℝ) := by rw [← Real.rpow_add_one hL₀.ne']; norm_num
  exact (pow_le_pow_left₀ (show 0 ≤ r j by unfold r; positivity) hr 20).trans_eq (by
    rw [← Real.rpow_mul_natCast hL₀.le]
    norm_num [Real.rpow_ofNat])

end QG.Scalar.Fields
