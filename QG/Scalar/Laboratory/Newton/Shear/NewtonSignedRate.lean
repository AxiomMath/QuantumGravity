import QG.Canonical.CellRegion
import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowPrices

/-! A uniform evolution price for active dyads along a signed Newton arc. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open QG.Scalar.Integration.RegisteredContinuation (WindowTests)

set_option autoImplicit false

/-- On a fixed positive energy interval, one price bounds the window
rate of every active dyad and pays for up to five signed contributions. -/
theorem newton_signed_rate {A : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ}
    {W : Canonical.RadialDelay.Windows} {first : ℕ}
    (windows : WindowTests A (newtonWindowCost cost rate) W first)
    {a b B C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (t : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∃ M ≥ (0 : ℝ), Real.exp (|t| * (5 * M) + 1) ≤ L ^ (1 / 64 : ℝ) ∧
      ∀ e ∈ Set.Icc b B, ∀ i : ℕ, L * e / 4 ≤ a * Canonical.CellRegion.scale i →
        a * Canonical.CellRegion.scale i ≤ 4 * (L * e) →
        C * (1 + |rate (W.stage (Canonical.CellRegion.scale i))|) ≤ M := by
  classical
  have hTime := newton_window_time_price windows (α := 1 / 2) (β := 32)
    (by norm_num) (by norm_num) (show 0 ≤ 5 * C by positivity) t
  filter_upwards [eventually_ge_atTop (1 : ℝ), hTime,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (4 * a / b),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 31)).eventually_ge_atTop (4 * B / a)]
    with L hL hPrice hLow hHigh
  have hL₀ := zero_lt_one.trans_le hL
  let lo := L ^ (1 / 2 : ℝ)
  let hi := L ^ (32 : ℝ)
  have hRange : lo ≤ hi := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hLoSq : lo * lo = L := by
    dsimp only [lo]
    rw [← Real.rpow_add hL₀, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hLower : a * lo ≤ L * b / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    calc
      _ = (4 * a) * lo := by ring
      _ ≤ (lo * b) * lo :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hLow) (Real.rpow_nonneg hL₀.le _)
      _ = L * b := by rw [mul_right_comm, hLoSq]
  have hHiPow : L * L ^ (31 : ℝ) = hi := by
    calc
      _ = L ^ (1 : ℝ) * L ^ (31 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL₀, show (1 : ℝ) + 31 = 32 by norm_num]
  have hUpper : 4 * (L * B) ≤ a * hi := by
    calc
      _ = L * (4 * B) := by ring
      _ ≤ L * (L ^ (31 : ℝ) * a) := mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp hHigh) hL₀.le
      _ = a * (L * L ^ (31 : ℝ)) := by ring
      _ = _ := by rw [hHiPow]
  let J := (Finset.range (W.stage hi + 1)).filter
    (fun j => ∃ r ∈ Set.Icc lo hi, W.stage r = j)
  have hStage (r : ℝ) (hr : r ∈ Set.Icc lo hi) : W.stage r ∈ J :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (W.increasing hr.2)),
      r, hr, rfl⟩
  obtain ⟨j, hj, hMax⟩ := Finset.exists_max_image J (fun j => C * (1 + |rate j|))
    ⟨W.stage lo, hStage lo ⟨le_rfl, hRange⟩⟩
  let M := C * (1 + |rate j|)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨r, hr, hrj⟩ := (Finset.mem_filter.mp hj).2
  have hWindow : NewtonWindowPrice W rate (1 / 2) 32 (5 * C) L (5 * M) := by
    refine ⟨r, hr, ?_⟩
    rw [hrj]
    exact (mul_assoc 5 C (1 + |rate j|)).symm.le
  refine ⟨M, hM, hPrice (by positivity) hWindow, ?_⟩
  intro e he i hiLow hiHigh
  have hDyad : Canonical.CellRegion.scale i ∈ Set.Icc lo hi := by
    refine ⟨(mul_le_mul_iff_right₀ ha).mp ?_, (mul_le_mul_iff_right₀ ha).mp ?_⟩
    · exact hLower.trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left he.1 hL₀.le) (by norm_num)).trans hiLow)
    · exact hiHigh.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he.2 hL₀.le) (by norm_num)).trans hUpper)
  exact hMax _ (hStage _ hDyad)

end QG.Scalar.Laboratory
