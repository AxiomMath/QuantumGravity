import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationPairing
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonRemainderNeighbourhood

/-! Differentiate the stationary scaling law on the strong phase.
The reciprocal dilation is the physical pullback, including its
amplitude normalization. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private inverseShear from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

private abbrev E := ↥freeSpace

private theorem remainder_derivative (c : Constants) :
    ∃ r > (0:ℝ), ∀ x : E, ‖x‖ < r →
      HasFDerivAt (trialEinsteinPhysicalRemainder c)
        (trialWeakPhasePair ((trialEinsteinPhysicalGradient c).gradient x)) x := by
  have h : ∀ᶠ x : E in 𝓝 0,
      HasFDerivAt (trialEinsteinPhysicalRemainder c)
        (trialWeakPhasePair ((trialEinsteinPhysicalGradient c).gradient x)) x := by
    filter_upwards [(trialEinsteinPhysicalRemainder_analytic c).eventually_analyticAt,
      (trialEinsteinPhysicalGradient c).agrees] with x hx hg
    rw [Function.comp_apply] at hg
    rw [← hg]
    exact hx.differentiableAt.hasFDerivAt
  simpa only [Metric.eventually_nhds_iff, dist_zero_right] using h

/-- The physical remainder gradient scales exactly wherever the
stationary identity holds locally and both points are in the analytic
gradient ball. The equality holds in the strong phase. -/
theorem newton_scaled_gradient (c : Constants) :
    ∃ r > (0:ℝ), ∀ {a s : ℝ}, 0 < a → ∀ hs : 1 ≤ s,
      3 * Real.sqrt (c.mass*a) < (einsteinStationary c).radius →
      ∀ {x : E}, Real.sqrt (Fintype.card Component) * ‖inverseShear c x‖ <
        Real.sqrt (c.mass*a) / 4 → s * weakNorm (inverseShear c x)^2 < 2 * (c.mass*a) →
      let D := newtonPhaseDilation (zero_lt_one.trans_le hs)
      let G := (trialEinsteinPhysicalGradient c).gradient
      ‖x‖ < r → ‖D x‖ < r → G (D x) = D (G x) := by
  obtain ⟨r,hr,hD⟩ := remainder_derivative c
  refine ⟨r,hr,?_⟩
  intro a s ha hs hR x hx hu D G h₀ h₁
  have hs₀ := zero_lt_one.trans_le hs
  let F := trialEinsteinPhysicalRemainder c
  have scale : F =ᶠ[𝓝 x] (fun z => s⁻¹ * F (D z)) := by
    filter_upwards [newton_remainder_neighbourhood ha hs hR hx hu] with z hz
    exact (inv_mul_cancel_left₀ hs₀.ne' _).symm.trans
      (congrArg (s⁻¹ * ·) hz.symm)
  have pulled := newton_dilated_pair hs₀ (x := x) (hD _ h₁)
  have h : G x = newtonPhaseDilation (inv_pos.mpr hs₀) (G (D x)) :=
    (newton_gradient_eq (hD x h₀)).symm.trans
      (newton_gradient_eq (pulled.congr_of_eventuallyEq scale))
  rw [h]
  have hi := DFunLike.congr_fun (newtonPhaseDilation_inverse (inv_pos.mpr hs₀)) (G (D x))
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,inv_inv] using hi.symm

end QG.Scalar.Laboratory
