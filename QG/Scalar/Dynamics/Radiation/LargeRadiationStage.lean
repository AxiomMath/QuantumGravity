import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadThinJoint
import QG.Scalar.Fields.Newton.Activation.HighSignedRate

/-! The joint stage rate pays the signed and thin inputs on the original windows. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open private high_stage_base from QG.Scalar.Fields.Newton.Spin.HighStagePrice

set_option autoImplicit false

theorem radiation_stage_prices {c : Constants} {C₀ a : ℝ} {ℓ old cost : ℕ → ℝ}
    {bits : ℕ → ℕ} {price : ℕ → ℕ → ℝ}
    {E : QG.Scalar.Integration.ScheduleInputs} {W : Canonical.RadialDelay.Windows} {first : ℕ}
    (hw : Tendsto ℓ atTop atTop) (slow : ∀ᶠ j in atTop, bits j ≤ j)
    (windows : WindowTests E (newtonWindowCost cost
      (highStageRate (highSignedRate c C₀ ℓ a bits old) (broadThinJointCost ℓ price))) W first) :
    let base := highSignedRate c C₀ ℓ a bits old
    let rate := highStageRate base (broadThinJointCost ℓ price)
    (∀ᶠ j in atTop, base j ≤ |rate j|) ∧
    (∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|) ∧
    WindowTests E (newtonWindowCost cost (highStageRate base price)) W first := by
  intro base rate
  obtain ⟨hRate, hThin⟩ := broad_thin_joint hw slow base price
  refine ⟨Eventually.of_forall ?_, hThin, ?_⟩
  · intro j
    obtain ⟨hOne, hBase, _⟩ := high_stage_base base (broadThinJointCost ℓ price) j
    have hPower : |base j| ≤ rate j := hBase.trans (le_self_pow₀ hOne (Nat.succ_ne_zero j))
    exact (le_abs_self _).trans (hPower.trans (le_abs_self _))
  · intro r hr
    let j := W.stage r
    have hAbs : |highStageRate base price j| ≤ |rate j| := calc
      _ = highStageRate base price j := abs_of_nonneg (by unfold highStageRate; positivity)
      _ ≤ rate j := hRate j
      _ ≤ _ := le_abs_self _
    have hCost : newtonWindowCost cost (highStageRate base price) j ≤ newtonWindowCost cost rate j :=
      max_le_max le_rfl (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hAbs) (by positivity)))
    exact ⟨hCost.trans (windows r hr).1, (windows r hr).2⟩

end QG.Scalar.Dynamics.Radiation
