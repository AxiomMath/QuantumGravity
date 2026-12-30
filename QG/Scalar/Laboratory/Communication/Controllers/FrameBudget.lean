import QG.Scalar.Laboratory.Communication.Controllers.UnitTails
import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightDifference
import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightScale

/-! One fixed-stage threshold works for any number of dated rows.
Only the common squared difference and undilated graph prices enter. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson
open private frameRightDifference_norm from QG.Scalar.Laboratory.Communication.WorkingSpace.FlightDifference

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {j : ℕ}

private theorem frame_scale (N : ℕ) (hj : 124 ≤ (j : ℝ))
    (hs : (physicalS j)⁻¹ ≤ (j : ℝ)^(-((N+8 : ℕ) : ℤ)))
    {B C : ℝ≥0∞} (hB : B ≤ ENNReal.ofReal j) (hC : C ≤ ENNReal.ofReal j) :
    let A := ENNReal.ofReal (((j : ℝ)^(N+1))⁻¹ ^ 2) * C
    ENNReal.ofReal (120 * (j : ℝ)^6 / (physicalS j)^2) * B + 2 * (A + A) ≤ rapidCost j N := by
  let J := (j : ℝ)
  have hp : 0 < J := by dsimp [J]; linarith
  have hJ : 1 ≤ J := by dsimp [J]; linarith
  have hS : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
  rw [zpow_neg, zpow_natCast] at hs
  let a : ℝ := (J^(N+1))⁻¹
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hHigh : 120 * J^6 / (physicalS j)^2 * J ≤ 120 * a := by
    rw [div_eq_mul_inv, ← inv_pow]
    have hs' := (sq_le (by positivity : 0 ≤ (physicalS j)⁻¹)
      (inv_le_one_of_one_le₀ hS)).trans hs
    calc
      _ ≤ 120 * J^6 * (J^(N+8))⁻¹ * J := by gcongr
      _ = 120 * a := by
        rw [show N+8 = N+1+7 by omega, pow_add _ (N+1), mul_inv]
        dsimp only [a]
        field_simp
  have hLow : a^2 * J ≤ a := by
    have h₁ : a * J ≤ 1 := by
      rw [show a = (J^(N+1))⁻¹ from rfl, inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_self_pow₀ hJ (by omega)
    rw [pow_two, mul_assoc]
    exact mul_le_of_le_one_right ha h₁
  have hLow' : ENNReal.ofReal (a^2) * C ≤ ENNReal.ofReal a := by
    refine (mul_le_mul_right hC _).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hLow
  have hHigh' : ENNReal.ofReal (120 * J^6 / (physicalS j)^2) * B ≤ ENNReal.ofReal (120*a) := by
    refine (mul_le_mul_right hB _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hHigh
  refine le_trans (add_le_add hHigh' (mul_le_mul_right (add_le_add hLow' hLow') 2)) ?_
  change _ ≤ ENNReal.ofReal (J^(-(N : ℤ)))
  rw [← ENNReal.ofReal_add ha ha, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity), zpow_neg, zpow_natCast]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 124 * a := by ring
    _ ≤ J * a := mul_le_mul_of_nonneg_right hj ha
    _ = _ := by dsimp only [a]; rw [pow_succ]; field_simp

/-- For each power in the final multiplier loss, one more unit-scale
power suffices. No measured date, row, or density column enters the threshold. -/
theorem eventually_frame_exit (hF : x.F = S.fock c.hbar) (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ (D : Labels x j) {u : ℕ → Forty → x.H.E} {B C : ℝ≥0∞},
    B ≤ ENNReal.ofReal j → C ≤ ENNReal.ofReal j →
    FrameDifference j u B → UnitGraph S j (N+1) u C →
    ∀ b, (∀ i, highColumn D (u i) (b i)) → multiplierLoss u b ≤ rapidCost j N := by
  have hmass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop 124, eventually_rapid_scale (N+8),
    ht.eventually (gt_mem_nhds (half_pos hmass))] with j hj hs hcut
  intro D u B C hB hC hDiff hUnit b hb
  have hj' : 124 ≤ (j : ℝ) := by exact_mod_cast hj
  have hE : (j : ℝ) ≤ c.mass / 2 * physicalS j := by
    have hS : 0 < physicalS j := by unfold physicalS; positivity
    exact le_of_lt ((div_lt_iff₀ hS).mp (by simpa only [pow_one, physicalS] using hcut))
  have hLow := hUnit.omitted hF (by linarith only [hj']) hE
  refine (multiplierLoss_le D (by omega) hb (B := B) ?_).trans
    ((add_le_add le_rfl (mul_le_mul_right (add_le_add hLow.1 hLow.2) 2)).trans
      (frame_scale N hj' hs hB hC))
  intro i k
  simpa only [frameRightDifference_norm (j := j) (hDiff.finite _), frameRightShift, frameRightPhase]
    using hDiff.bound i k

end QG.Scalar.Measurements.Laboratory
