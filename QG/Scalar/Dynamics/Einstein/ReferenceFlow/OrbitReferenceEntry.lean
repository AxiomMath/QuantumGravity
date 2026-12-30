import QG.Scalar.Laboratory.Newton.Flow.NewtonCentreRegularity
import QG.Scalar.Dynamics.Einstein.Transport.OrbitBounds
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearLimit
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitStepSelect

/-! Weighted convergence of the incident physical energy from its unsheared limit. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry.Dirichlet
  (amplitude_norm_of_order x_sub xNorm_sub_le_add xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory (newtonStrongCentre newton_centre_smooth newton_energy_label)
open private orbit_moment_bounds from QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels

set_option autoImplicit false

/-- The incident energy converges to the sheared reference at every fixed
order, and its squared mass converges on the same sequence. -/
theorem orbit_reference_entry {c : Constants} (A : Shear c)
    {L : ℕ → ℝ} {x : ℕ → Amp} {v : Amp}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hx : BroadEntry c L (fun _ => 1) x) (hv : SmoothEnergy v)
    (hLimit : Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (x n)) - v))
      atTop (𝓝 0)) :
    let y := fun n => toEnergy c (x n)
    let u := newtonStrongCentre c v
    (∀ n, SmoothEnergy (y n)) ∧
      (∀ m, Tendsto (fun n => xNorm m (y n - u)) atTop (𝓝 0)) ∧
      Tendsto (fun n => xNorm 0 (y n)^2) atTop (𝓝 (normAmp u^2)) := by
  intro y u
  have hInput := orbit_bounded_input hx
  have hEnergy (n m : ℕ) := newton_energy_label c m (hInput.valid n) (hInput.weighted n (m + 1))
  have hy (n : ℕ) : SmoothEnergy (y n) := fun m => (hEnergy n m).1
  have hu : SmoothEnergy u := newton_centre_smooth c hv
  have hDiff (n : ℕ) : SmoothEnergy (y n - u) := fun m => x_sub (hy n m) (hu m)
  have hTwo : Tendsto (fun n => xNorm 2 (y n - u)) atTop (𝓝 0) :=
    orbit_unshear_limit A hL hl hx (hv 2) hLimit
  have hZero : Tendsto (fun n => normAmp (y n - u)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun n => (amplitude_norm_of_order (hDiff n 2)).2) hTwo
  have hOrders : ∀ m, Tendsto (fun n => xNorm m (y n - u)) atTop (𝓝 0) := by
    refine xNorm_tendsto_zero_of_normAmp hDiff (fun m => ?_) hZero
    obtain ⟨D, _, hMoment⟩ := orbit_moment_bounds hInput (m + 1)
    refine ⟨Real.sqrt c.hbar * D + xNorm m u, fun n => ?_⟩
    exact (xNorm_sub_le_add (hy n m) (hu m)).trans
      (add_le_add ((hEnergy n m).2.trans
        (mul_le_mul_of_nonneg_left (hMoment n) (Real.sqrt_nonneg _))) le_rfl)
  have hMass := orbit_norm_limit (fun n => hy n 0) (hu 0) (hOrders 0)
  exact ⟨hy, hOrders, by simpa only [xNorm_zero_eq_normAmp u] using hMass.pow 2⟩

end QG.Scalar.Dynamics.Einstein
