import QG.ScalarModel.BlackHoles.SharpGuard
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The selector weight prescribed for the joint high clock. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Fields
open ScalarModel

def selectorWeight (a : ℝ) := 2 + Real.log (Real.log (Real.exp (Real.exp 1) + max 0 a))

theorem selectorWeight_eq {a : ℝ} (ha : 0 ≤ a) :
    selectorWeight a = 2 + Real.log (Real.log (Real.exp (Real.exp 1) + a)) := by
  rw [selectorWeight, max_eq_right ha]

private theorem log_lower (a : ℝ) : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + max 0 a) :=
  (Real.le_log_iff_exp_le (by positivity)).mpr (le_add_of_nonneg_right (le_max_left _ _))

theorem selectorWeight_mono : Monotone selectorWeight := by
  intro a b h
  exact add_le_add le_rfl (Real.log_le_log ((Real.exp_pos 1).trans_le (log_lower a))
    (Real.log_le_log (by positivity) (add_le_add le_rfl (max_le_max le_rfl h))))

theorem selectorWeight_lower (a : ℝ) : 3 ≤ selectorWeight a := by
  have h := Real.log_le_log (Real.exp_pos 1) (log_lower a)
  rw [Real.log_exp] at h
  unfold selectorWeight
  linarith

theorem selectorWeight_limit : Tendsto selectorWeight atTop atTop := by
  have ht : Tendsto (fun a : ℝ => Real.exp (Real.exp 1) + max 0 a) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun a => (le_max_right _ _).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)) tendsto_id
  exact tendsto_atTop_mono (fun a => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2))
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht))

theorem selectorWeight_slow : subpower atTop id selectorWeight 0 := by
  intro ε hε
  have h := (isLittleO_log_rpow_atTop hε).def (by norm_num : (0 : ℝ) < 1/2)
  filter_upwards [h, eventually_ge_atTop (Real.exp (Real.exp 1)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 + Real.log 2))] with a ha hlarge hlog
  have hp := (Real.exp_pos _).trans_le hlarge
  have ht := Real.log_le_log (show 0 < Real.exp (Real.exp 1) + a by positivity)
    (show Real.exp (Real.exp 1) + a ≤ 2 * a by linarith)
  rw [Real.log_mul (by norm_num) hp.ne'] at ht
  have hl := log_lower a
  rw [max_eq_right hp.le] at hl
  have hb := Real.log_le_self ((Real.exp_pos 1).le.trans hl)
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp ε)] at ha
  rw [abs_of_nonneg (le_trans (by norm_num) (selectorWeight_lower a)), selectorWeight_eq hp.le,
    id, zero_add]
  linarith [le_abs_self (Real.log a)]

theorem selectorWeight_spec :
    Monotone selectorWeight ∧ (∀ a, 1 ≤ selectorWeight a) ∧
      Tendsto selectorWeight atTop atTop ∧ subpower atTop id selectorWeight 0 :=
  ⟨selectorWeight_mono, fun a => le_trans (by norm_num) (selectorWeight_lower a),
    selectorWeight_limit, selectorWeight_slow⟩

end QG.Scalar.Fields
