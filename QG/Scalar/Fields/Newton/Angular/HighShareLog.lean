import QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

/-! The logarithmic colour share at a moving signed strength. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open private logTransition logTransition_smooth logFactor_eq logArgument
  from QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets
open private softAngle from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false

/-- Fixed positive charge parameters affect the logarithmic argument by a
term tending to zero, so the complementary colour share has the sine limit. -/
theorem high_share_colour_limit {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    {n ρ : ℕ → ℝ} (hn : Tendsto n atTop atTop) (hρ : ∀ᶠ m in atTop, ρ m ≠ 0)
    {u : ℝ} (hu : Tendsto (fun m => Real.log ((ρ m)^2) / Real.log (n m)) atTop (𝓝 u)) :
    Tendsto (fun m => 1 - (newtonColourLogFactor δ a (n m) ((ρ m)^2))^2)
      atTop (𝓝 (Real.sin (softAngle (Real.smoothTransition (4 * u + 2)))^2)) := by
  have hInv : Tendsto (fun m => (Real.log (n m))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hn)
  have hArg : Tendsto (fun m => logArgument δ a (n m) ((ρ m)^2)) atTop (𝓝 u) := by
    have hAdd := hu.add (hInv.const_mul (Real.log a - Real.log (δ ^ 2)))
    rw [mul_zero, add_zero] at hAdd
    refine hAdd.congr' ?_
    filter_upwards [hρ] with m hm
    have hρ₂ := pow_ne_zero 2 hm
    dsimp only [logArgument]
    rw [Real.log_div (mul_ne_zero ha.ne' hρ₂) (pow_ne_zero 2 hδ.ne'), Real.log_mul ha.ne' hρ₂]
    ring
  have hCos : Tendsto (fun m => newtonColourLogFactor δ a (n m) ((ρ m)^2))
      atTop (𝓝 (logTransition u)) := by
    refine ((logTransition_smooth.continuous.tendsto u).comp hArg).congr' ?_
    filter_upwards [hρ] with m hm
    rw [Function.comp_apply, logFactor_eq, ite_eq_right (pow_ne_zero 2 hm)]
  have hShare := (tendsto_const_nhds (x := (1 : ℝ))).sub (hCos.pow 2)
  have hTrig : 1 - logTransition u ^ 2 =
      Real.sin (softAngle (Real.smoothTransition (4 * u + 2))) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (softAngle (Real.smoothTransition (4 * u + 2)))
    change 1 - Real.cos (softAngle (Real.smoothTransition (4 * u + 2))) ^ 2 = _
    linarith only [h]
  simpa only [hTrig] using hShare

end QG.Scalar.Fields
