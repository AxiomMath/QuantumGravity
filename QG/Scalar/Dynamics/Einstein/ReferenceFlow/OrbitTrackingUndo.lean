import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearLimit

/-! The physical undo transfers the tracked order-two limit to the unsheared reference. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add)
open QG.Scalar.Laboratory
  (newtonStrongCentre newton_strong_centre newton_strong_centre_inverse newton_energy_label)
open QG.Scalar.Scattering (trialEinsteinInverse)

set_option autoImplicit false

/-- A tracked limit at the uncut forward centre converges to the original
reference after the actual stage-dependent undo. -/
theorem orbit_tracking_undo {c : Constants} (A : Shear c)
    {L : ℕ → ℝ} {x : ℕ → Amp} {v : Amp}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hx : BroadEntry c L (fun _ => 1) x) (hv : X 2 v)
    (hLimit : Tendsto (fun n => xNorm 2 (toEnergy c (x n) - newtonStrongCentre c v))
      atTop (𝓝 0)) :
    Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (x n)) - v)) atTop (𝓝 0) := by
  let w := newtonStrongCentre c v
  let u (n : ℕ) := toEnergy c (x n)
  let z (n : ℕ) := toEnergy c (scaleKickCentre A (L n) (x n))
  obtain ⟨_, _, hCentre⟩ := newton_strong_centre c
  have hw : X 2 w := (hCentre hv).1
  have hww : X 2 (newtonStrongCentre c w) := (hCentre hw).1
  have hKick := orbit_shear_limit A hL hl hx hw hLimit
  have hKicked := orbit_bounded_shear A hL hl hx
  have hu (n : ℕ) : X 2 (u n) :=
    (newton_energy_label c 2 (hx.input.valid n) (hx.input.weighted n 3)).1
  have hz (n : ℕ) : X 2 (z n) :=
    (newton_energy_label c 2 (hKicked.input.valid n) (hKicked.input.weighted n 3)).1
  have hUncut : w - (newtonStrongCentre c w - w) = v := by
    calc
      _ = trialEinsteinInverse c w := by
        simp only [newtonStrongCentre, trialEinsteinInverse, add_sub_cancel_left]
      _ = v := newton_strong_centre_inverse c hv
  have hSub (f g : Amp) : toEnergy c (f - g) = toEnergy c f - toEnergy c g := by
    funext k
    simp only [toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
  have hUpper : Tendsto (fun n => xNorm 2 (u n - w) +
      (xNorm 2 (z n - newtonStrongCentre c w) + xNorm 2 (u n - w))) atTop (𝓝 0) := by
    simpa only [add_zero] using hLimit.add (hKick.add hLimit)
  refine squeeze_zero (fun _ => xNorm_nonneg _ _) (fun n => ?_) hUpper
  have hEq : toEnergy c (responseUndo A (L n) (x n)) - v =
      (u n - w) - ((z n - newtonStrongCentre c w) - (u n - w)) := by
    rw [responseUndo, hSub, hSub, ← hUncut]
    change u n - (z n - u n) - (w - (newtonStrongCentre c w - w)) = _
    abel
  rw [hEq]
  have hU := x_sub (hu n) hw
  have hZ := x_sub (hz n) hww
  exact (xNorm_sub_le_add hU (x_sub hZ hU)).trans (add_le_add le_rfl (xNorm_sub_le_add hZ hU))

end QG.Scalar.Dynamics.Einstein
