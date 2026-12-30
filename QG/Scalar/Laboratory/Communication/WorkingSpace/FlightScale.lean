import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightPrice

/-! Uniform prices on the signed laboratory interval. The two
exponential scale errors are absorbed before fixing a date, drive,
or column. -/

noncomputable section
open Filter Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

theorem eventually_rapid_scale (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, (physicalS j)⁻¹ ≤ (j : ℝ)^(-(N : ℤ)) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt N (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop 1, h.eventually (gt_mem_nhds zero_lt_one)] with j hj hSmall
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hBound : (j : ℝ)^N < physicalS j := by
    simpa only [one_mul] using (div_lt_iff₀ hS).mp hSmall
  rw [zpow_neg, zpow_natCast]
  exact inv_anti₀ (by positivity) hBound.le

private theorem eventually_fit_scale :
    ∀ᶠ j : ℕ in atTop, (5 * physicalS j * Real.exp (-physicalS j))^2 ≤ (physicalS j)⁻¹ := by
  have hS : Tendsto physicalS atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hS).const_mul 5
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with j hj
  have hOne : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
  have hPos : 0 < physicalS j := zero_lt_one.trans_le hOne
  have h₁ : 5 * physicalS j * Real.exp (-physicalS j) ≤ (physicalS j)⁻¹ := by
    rw [← one_div, le_div_iff₀ hPos]
    convert hj.le using 1
    simp only [Function.comp_apply]
    ring
  exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans
    (sq_le (by positivity) (inv_le_one_of_one_le₀ hOne))

private theorem flight_price_bound {j N : ℕ} (hj : 400 ≤ j) :
    let A := rapidCost j (N+3)
    let L := ENNReal.ofReal ((5*(j : ℝ))^2)
    4 * (A + A + L*A + L*A) ≤ rapidCost j N := by
  let J := (j : ℝ)
  have hJ : 400 ≤ J := by dsimp [J]; exact_mod_cast hj
  have hPos : 0 < J := by linarith
  let B := J^(-((N+3 : ℕ) : ℤ))
  have hB : 0 ≤ B := (zpow_pos hPos _).le
  have hR : J^(-(N : ℤ)) = J^3 * B := by
    rw [← zpow_natCast, show B = J^(-((N+3 : ℕ) : ℤ)) from rfl, ← zpow_add₀ hPos.ne']
    congr 1
    omega
  change 4 * (ENNReal.ofReal B + ENNReal.ofReal B + ENNReal.ofReal ((5*J)^2) * ENNReal.ofReal B +
    ENNReal.ofReal ((5*J)^2) * ENNReal.ofReal B) ≤ ENNReal.ofReal (J^(-(N : ℤ)))
  rw [hR, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add hB hB,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (8 + 200*J^2) * B := by ring
    _ ≤ J^3 * B := mul_le_mul_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_right hJ (sq_nonneg J)]) hB

/-- Both signs and all dates use the same prior threshold. -/
theorem eventually_flightPrice (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {ι : Type} {A : OscFrame w ι} {ε : ℝ}
      (U : Canonical.Timing.StockBand A j ε),
      U.B = QG.Scalar.Laboratory.LabTriangle.triangle → ‖U.d‖ ≤ (j : ℝ) →
      ∀ h : ℝ, |h| ≤ 5 * physicalS j →
      flightPrice U h (rapidCost j (N+3)) (rapidCost j (N+3)) ≤ rapidCost j N := by
  filter_upwards [eventually_ge_atTop 400, eventually_rapid_scale (N+3), eventually_fit_scale]
    with j hj hScale hFit
  intro ι A ε U hB hd h hh
  have hOne : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
  have hPos : 0 < physicalS j := zero_lt_one.trans_le hOne
  have hK : ‖U.kernel‖ ≤ (j : ℝ) := by
    have hj' : 2 ≤ j := by omega
    rw [kernel_eq U hB hj']
    exact (interaction_norm _ _ _).trans hd
  have hRatio : |h / physicalS j| ≤ 5 := by
    rw [abs_div, abs_of_pos hPos, div_le_iff₀ hPos]
    exact hh
  have hLeak : (physicalS j)^(-4 : ℤ) ≤ (physicalS j)⁻¹ := by
    rw [← zpow_neg_one]
    exact zpow_le_zpow_right₀ hOne (by norm_num)
  have hErr : (|h| * Real.exp (-physicalS j))^2 ≤ (j : ℝ)^(-((N+3 : ℕ) : ℤ)) :=
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le) 2).trans (hFit.trans hScale)
  apply le_trans _ (flight_price_bound (N := N) hj)
  apply mul_le_mul' le_rfl
  apply add_le_add (add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hErr)) _) _
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (mul_le_mul hRatio hd (norm_nonneg _) (by norm_num)) 2)) le_rfl
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (mul_le_mul hRatio hK (norm_nonneg _) (by norm_num)) 2))
      (ENNReal.ofReal_le_ofReal (hLeak.trans hScale))

end QG.Scalar.Measurements.Laboratory
