import QG.Scalar.Fields.Newton.Activation.ShortRawReduction
import QG.Scalar.Fields.Newton.Activation.ShortActiveExpansion
import QG.Scalar.Fields.Newton.Activation.NewtonRawPrice

/-! One window price for both Newton tests and all fixed orders of
the signed wait. The stage number bounds the orders charged there. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open private validStage from QG.Scalar.Fields.Newton.Spin.NewtonWickCost

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable (c : Constants) (C₀ : ℝ) (ℓ : ℕ → ℝ) (a : ℝ) (b : ℕ → ℕ)

/-- A price for the six physical readings on the two lower edges. -/
def shortRawPrice (q j : ℕ) : ℝ :=
  if h : 0 < a ∧ validStage (fun k => (b k : ℝ)) ℓ j then
    (short_raw_stage q c h.1 b ℓ j h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else 1

/-- Both exterior factors and the full biased, saturated middle,
before choosing the polynomial witnesses. -/
def shortRowPrice (q : ℕ) : ℕ → ℝ :=
  if h : 0 < a ∧ 0 < C₀ then
    (short_active_expansion q c h.1 h.2 b ℓ (shortRawPrice c ℓ a b q)).choose
  else fun _ => 1

/-- Use this rate in the existing signed selection. Its absolute
value dominates both the Newton rate and every fixed joint price. -/
def shortSignedRate (j : ℕ) : ℝ :=
  |newtonSignedRate c C₀ ℓ a b j| +
    ∑ q ∈ Finset.range (j+1), |shortRowPrice c C₀ ℓ a b q j|

theorem short_row_price_le {q j : ℕ} (h : q ≤ j) :
    shortRowPrice c C₀ ℓ a b q j ≤ |shortSignedRate c C₀ ℓ a b j| := by
  unfold shortSignedRate
  exact (le_abs_self _).trans ((Finset.single_le_sum
    (f := fun i => |shortRowPrice c C₀ ℓ a b i j|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)))

theorem short_newton_windows {E : QG.Scalar.Integration.ScheduleInputs} {cost : ℕ → ℝ}
    {W : Canonical.RadialDelay.Windows} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost (shortSignedRate c C₀ ℓ a b)) W first) :
    WindowTests E (newtonWindowCost cost (newtonSignedRate c C₀ ℓ a b)) W first := by
  intro r hr j
  refine ⟨le_trans ?_ (windows r hr).1,(windows r hr).2⟩
  have h : |newtonSignedRate c C₀ ℓ a b j| ≤ |shortSignedRate c C₀ ℓ a b j| :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (le_abs_self _)
  exact max_le_max le_rfl (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity)))

/-- The exponential estimate on a near annulus pays every subpower
target. Scale its time argument by the reciprocal target exponent. -/
theorem short_near_rate {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ}
    {W : Canonical.RadialDelay.Windows} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) W first)
    {u lo hi δ : ℝ} (hu : 0 < u) (hlo : 0 < lo) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ e ∈ Set.Icc lo hi, ∀ i : ℕ,
      L*e/4 ≤ u * Canonical.CellRegion.scale i →
      u * Canonical.CellRegion.scale i ≤ 4*(L*e) →
      |rate (W.stage (Canonical.CellRegion.scale i))| ≤ L ^ δ := by
  filter_upwards [QG.Scalar.Laboratory.newton_signed_rate windows (B := hi) hu hlo zero_le_one δ⁻¹,
    eventually_ge_atTop (1:ℝ)] with L h hL
  obtain ⟨D,hD,hExp,cost⟩ := h
  intro e he i h₁ h₂
  have hRate := cost e he i h₁ h₂
  rw [one_mul] at hRate
  have hExp' := hExp.trans (Real.rpow_le_self_of_one_le hL (by norm_num))
  have hPaid := Real.rpow_le_rpow (Real.exp_pos _).le hExp' hδ.le
  rw [← Real.exp_mul,abs_of_pos (inv_pos.mpr hδ)] at hPaid
  apply le_trans _ ((Real.add_one_le_exp _).trans hPaid)
  rw [add_mul, mul_right_comm δ⁻¹, inv_mul_cancel₀ hδ.ne']
  linarith only [hD,hδ,hRate]

end QG.Scalar.Fields
