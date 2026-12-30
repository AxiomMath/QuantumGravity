import QG.Scalar.Laboratory.Controls.Calendar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A single smooth drive profile for each physical slot, shared by all
presets. The half-progress level is attained uniquely at its center. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel.Lab QG.Canonical.Timing

private theorem smoothTransition_half_iff (x : ℝ) :
    Real.smoothTransition x = 1 / 2 ↔ x = 1 / 2 := by
  rw [Real.smoothTransition, div_eq_iff (Real.smoothTransition.pos_denom x).ne']
  constructor
  · intro h
    have he : expNegInvGlue x = expNegInvGlue (1 - x) := by linarith
    have hx : 0 < x := by
      by_contra! hx
      have hz := expNegInvGlue.zero_of_nonpos hx
      have hp := expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith)
      linarith
    have hy : 0 < 1 - x := by
      by_contra! hy
      have hz := expNegInvGlue.zero_of_nonpos hy
      have hp := expNegInvGlue.pos_of_pos hx
      linarith
    simp only [expNegInvGlue, not_le.mpr hx, not_le.mpr hy, ite_false] at he
    have he' := Real.exp_injective he
    field_simp [hx.ne', hy.ne'] at he'
    linarith
  · intro h
    subst x
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    ring

/-- The cumulative gate profile transitions in the central half of the
slot, leaving slack at both nominal faces. -/
def slotProgress (S : ℝ) (a : ℝ × ℝ) (u : ℝ) :=
  Real.smoothTransition ((S * u - a.1) / (a.2 / 2) + 1 / 2)

def slotProfile (S : ℝ) (a : ℝ × ℝ) : ℝ → ℝ := deriv (slotProgress S a)

private theorem slotProgress_smooth (S : ℝ) (a : ℝ × ℝ) {k : ℕ∞} :
    ContDiff ℝ k (slotProgress S a) := by
  exact Real.smoothTransition.contDiff.comp
    ((((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _).add contDiff_const)

private theorem slotProgress_integral {S : ℝ} {a : ℝ × ℝ} {v u : ℝ} :
    (∫ t in v..u, slotProfile S a t) = slotProgress S a u - slotProgress S a v := by
  apply intervalIntegral.integral_deriv_eq_sub
  · exact fun t _ => (slotProgress_smooth S a (k := 1)).differentiable (by norm_num) t
  · exact ((slotProgress_smooth S a (k := 1)).continuous_deriv (by norm_num)).intervalIntegrable _ _

private theorem slotProgress_start {S : ℝ} {a : ℝ × ℝ} (h : InteriorSlot S a) :
    slotProgress S a (-1) = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have ha : 0 < a.2 / 2 := by linarith [h.1]
  have hs : S * (-1) - a.1 ≤ -(1 / 2) * (a.2 / 2) := by linarith [h.1, h.2.1]
  have := (div_le_iff₀ ha).mpr hs
  linarith

private theorem slotProgress_stop {S : ℝ} {a : ℝ × ℝ} (h : InteriorSlot S a) :
    slotProgress S a 4 = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have ha : 0 < a.2 / 2 := by linarith [h.1]
  have hs : (1 / 2) * (a.2 / 2) ≤ S * 4 - a.1 := by linarith [h.1, h.2.2]
  have := (le_div_iff₀ ha).mpr hs
  linarith

theorem slotProfile_rate {S : ℝ} {a : ℝ × ℝ} (hS : 0 < S) (h : InteriorSlot S a) :
    slotRate S a (slotProfile S a) := by
  have ha : 0 < a.2 / 2 := by linarith [h.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    unfold slotProfile
    apply ContDiff.deriv'
    exact_mod_cast (slotProgress_smooth S a (k := (k : ℕ∞) + 1))
  · intro u
    apply Monotone.deriv_nonneg
    intro v w hvw
    apply Real.smoothTransition.monotone
    apply add_le_add_left
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hvw hS.le) _) ha.le
  · have hClosed : IsClosed {u : ℝ | |S * u - a.1| ≤ a.2 / 4} :=
      isClosed_le (((continuous_const.mul continuous_id).sub continuous_const).abs) continuous_const
    have hSupport : Function.support (slotProfile S a) ⊆ {u : ℝ | |S * u - a.1| ≤ a.2 / 4} := by
      intro u hu
      by_contra! hout
      have hout' : a.2 / 4 < |S * u - a.1| := lt_of_not_ge hout
      have hCont : ContinuousAt (fun v : ℝ => S * v - a.1) u := by fun_prop
      rcases lt_abs.mp hout' with hRight | hLeft
      · have hNear : ∀ᶠ v in 𝓝 u, a.2 / 4 < S * v - a.1 :=
          continuousAt_const.eventually_lt hCont hRight
        have he : slotProgress S a =ᶠ[𝓝 u] fun _ => (1 : ℝ) := hNear.mono fun v hv =>
          Real.smoothTransition.one_of_one_le (by
            have hh : (1 / 2 : ℝ) ≤ (S * v - a.1) / (a.2 / 2) :=
              (le_div_iff₀ ha).mpr (by linarith)
            linarith)
        exact hu (he.deriv_eq.trans (deriv_const u 1))
      · have hDate : S * u - a.1 < -(a.2 / 4) := by linarith
        have hNear : ∀ᶠ v in 𝓝 u, S * v - a.1 < -(a.2 / 4) :=
          hCont.eventually_lt continuousAt_const hDate
        have he : slotProgress S a =ᶠ[𝓝 u] fun _ => (0 : ℝ) := hNear.mono fun v hv =>
          Real.smoothTransition.zero_of_nonpos (by
            have hh : (S * v - a.1) / (a.2 / 2) ≤ -(1 / 2) :=
              (div_le_iff₀ ha).mpr (by linarith)
            linarith)
        exact hu (he.deriv_eq.trans (deriv_const u 0))
    intro u hu
    have hb : |S * u - a.1| ≤ a.2 / 4 := closure_minimal hSupport hClosed hu
    change |S * u - a.1| < a.2 / 2
    linarith
  · rw [slotProgress_integral, slotProgress_stop h, slotProgress_start h, sub_zero]

theorem slotProfile_midpoint {S : ℝ} {a : ℝ × ℝ} (h : InteriorSlot S a) (u : ℝ) :
    progress (slotProfile S a) u = 1 / 2 ↔ S * u = a.1 := by
  have ha : a.2 / 2 ≠ 0 := by linarith [h.1]
  rw [progress, slotProgress_integral, slotProgress_start h, sub_zero, slotProgress,
    smoothTransition_half_iff]
  constructor
  · intro hh
    have hz : (S * u - a.1) / (a.2 / 2) = 0 := by linarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right ha)
  · intro hh
    simp [hh]

end QG.Scalar.Laboratory
