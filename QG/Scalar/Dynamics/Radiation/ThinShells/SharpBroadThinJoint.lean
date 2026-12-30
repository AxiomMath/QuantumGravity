import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadThinSchedule
import QG.Scalar.Fields.Newton.Spin.HighStagePrice

/-! Pay the original stage prices and the thin-interval cost jointly. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open Fields (highStageRate)
open private high_stage_base from QG.Scalar.Fields.Newton.Spin.HighStagePrice
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false

/-- One price at each order covers its original cost and the thin cost
evaluated at the upper bound on the stage's reserve bits. -/
def broadThinJointCost (ℓ : ℕ → ℝ) (price : ℕ → ℕ → ℝ) (j p : ℕ) : ℝ :=
  max |price j p| (broadThinCost id ℓ j)

/-- The joint stage rate dominates the original rate, and its order-zero
term pays the actual thin cost on the eventual range of the reserve bits. -/
theorem broad_thin_joint {ℓ : ℕ → ℝ} {bits : ℕ → ℕ} (hw : Tendsto ℓ atTop atTop)
    (h : ∀ᶠ j in atTop, bits j ≤ j) (old : ℕ → ℝ) (price : ℕ → ℕ → ℝ) :
    (∀ j, highStageRate old price j ≤ highStageRate old (broadThinJointCost ℓ price) j) ∧
    (∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |highStageRate old (broadThinJointCost ℓ price) j|) := by
  constructor
  · intro j
    unfold highStageRate
    apply pow_le_pow_left₀ (by positivity)
    refine add_le_add le_rfl (Finset.sum_le_sum fun p _ => ?_)
    exact (le_max_left _ _ : |price j p| ≤ broadThinJointCost ℓ price j p).trans (le_abs_self _)
  · filter_upwards [h, hw.eventually_ge_atTop (0 : ℝ)] with j hj hWidth
    have hHeight : trialOrderedHeight (bits j) ≤ trialOrderedHeight j := by
      unfold trialOrderedHeight
      exact max_le_max le_rfl (Real.log_le_log (by positivity)
        (add_le_add le_rfl (Nat.cast_le.mpr hj)))
    obtain ⟨hBase, _, hTerm⟩ := high_stage_base old (broadThinJointCost ℓ price) j
    have hOrderZero : |broadThinJointCost ℓ price j 0| ≤ highStageRate old (broadThinJointCost ℓ price) j :=
      (hTerm 0 (Nat.zero_le j)).trans (le_self_pow₀ hBase (Nat.succ_ne_zero j))
    calc
      broadThinCost bits ℓ j ≤ broadThinCost id ℓ j :=
        mul_le_mul_of_nonneg_right hHeight (mul_nonneg hWidth (Real.sqrt_nonneg _))
      _ ≤ broadThinJointCost ℓ price j 0 := le_max_right _ _
      _ ≤ |broadThinJointCost ℓ price j 0| := le_abs_self _
      _ ≤ highStageRate old (broadThinJointCost ℓ price) j := hOrderZero
      _ ≤ _ := le_abs_self _

end QG.Scalar.Dynamics.Radiation
