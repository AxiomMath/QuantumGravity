import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardSupport
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseProjection
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterColumns
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftRows
import QG.Scalar.Scattering.Collision.Generators.Core

/-! A common physical energy cap for filling and hard columns before a probe. -/

noncomputable section

open Filter MeasureTheory
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open QG.Scalar.Scattering (boundedEnergy_iff)
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

/-- Both incident shell types have an ordinary cap proportional to the
same dyad in physical energy units. -/
theorem probeShell_cap {c : Constants} {C C₀ d θ α β : ℝ} (hd : 1 ≤ d) (hθ : 0 < θ)
    {v : completedHilbert.E}
    (h : ShiftOuterFilling c C C d 0 θ α β v ∨ ShiftOuterHard c C C₀ d θ v) :
    ShiftCap c (max 1 (c.mass*(C+1))*d) v := by
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hm : 0 ≤ c.mass := Real.sqrt_nonneg _
  have hScale : c.mass*((C+1)*d) ≤ max 1 (c.mass*(C+1))*d := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hd₀
  have hSupport : Supported (base c) v (fun _ k _ => Body.energy c k ≤ (C+1)*d) := by
    rcases h with hFill | hHard
    · intro n
      refine (hFill n).mono fun k hk σ hσ => ?_
      have hEnergy : Body.energy c k ≤ C*d := by
        simpa only [add_zero, Real.rpow_one] using (hk σ hσ).1.2
      exact hEnergy.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd₀)
    · exact fun n => (hHard n).mono fun _ hk σ hσ => (shell_hard_total hd hθ.le (hk σ hσ)).2
  apply (boundedEnergy_iff (x := base c) _ v).mpr
  intro n
  filter_upwards [hSupport n] with k hk hAbove
  rw [shell_impulse_physical_energy] at hAbove
  funext σ
  by_contra hσ
  exact hAbove.not_ge ((mul_le_mul_of_nonneg_left (hk σ hσ) hm).trans hScale)

end QG.Scalar.Dynamics.Radiation
