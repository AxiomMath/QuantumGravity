import QG.Scalar.Dynamics.Einstein.Transport.OrbitBounds
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceInterval
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTrackingUndo

/-! At a moving interior date the actual undo converges to the unsheared reference. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Geometry (xNorm_add_le)
open private orbit_moment_bounds from QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- Physical tracking at moving dates implies convergence of the actual
unsheared exit at the limiting interior date. -/
theorem orbit_tracking_exit {c : Constants} (A : Shear c)
    {a r T : ℝ} {u : Amp} {q : ℝ → Amp} (ref : OrbitReference c a r T u q)
    {L : ℕ → ℝ} {x : ℕ → Amp} (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hx : BroadEntry c L (fun _ => 1) x) {s : ℕ → ℝ} {t : ℝ}
    (hs : Tendsto s atTop (𝓝 t)) (ht : |t| < T) {v : Amp} (hv : X 2 v)
    (hCentre : q t = newtonStrongCentre c v)
    (hTrack : Tendsto (fun n => normAmp (toEnergy c (x n) - q (s n))) atTop (𝓝 0)) :
    Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (x n)) - v)) atTop (𝓝 0) := by
  have hNear : ∀ᶠ n in atTop, |s n| ≤ T :=
    ((continuous_abs.continuousAt.tendsto.comp hs).eventually_lt_const ht).mono fun _ hn => hn.le
  have hsWithin : Tendsto s atTop (𝓝[Icc (-T) T] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, hNear.mono fun _ hn => abs_le.mp hn⟩
  have hRef := (ref.continuous t (abs_le.mp ht.le)).tendsto.comp hsWithin
  have hDiff : Tendsto (fun n => newtonPoint (q (s n)) - newtonPoint (q t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using hRef.sub
      (tendsto_const_nhds (x := newtonPoint (q t)))
  have hWeak : Tendsto (fun n => weakNorm (newtonPoint (q (s n)) - newtonPoint (q t)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, weakNorm, map_zero, norm_zero] using
      (weakHilbert.continuous.continuousAt.tendsto.comp hDiff).norm
  have hq : SmoothEnergy (q t) := ref.orbit.smooth t ht.le
  have hMoving : Tendsto (fun n => normAmp (q (s n) - q t)) atTop (𝓝 0) :=
    hWeak.congr' (hNear.mono fun n hn => newton_point_distance (ref.orbit.smooth _ hn 2) (hq 2))
  let y (n : ℕ) := toEnergy c (x n)
  have hInput := orbit_bounded_input hx
  have hEnergy (n m : ℕ) := newton_energy_label c m (hInput.valid n) (hInput.weighted n (m + 1))
  have hy (n : ℕ) : SmoothEnergy (y n) := fun m => (hEnergy n m).1
  have hZero : Tendsto (fun n => normAmp (y n - q t)) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun n => normAmp (y n - q (s n)) + normAmp (q (s n) - q t))
        atTop (𝓝 0) := by simpa only [y, add_zero] using hTrack.add hMoving
    refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ hUpper
    filter_upwards [hNear] with n hn
    have hSum : y n - q (s n) + (q (s n) - q t) = y n - q t := by abel
    rw [← hSum]
    have hqs := ref.orbit.smooth (s n) hn
    simpa only [xNorm_zero_eq_normAmp] using
      xNorm_add_le (x_sub (hy n 0) (hqs 0)) (x_sub (hqs 0) (hq 0))
  have hOrders : ∀ m, Tendsto (fun n => xNorm m (y n - q t)) atTop (𝓝 0) := by
    refine xNorm_tendsto_zero_of_normAmp (fun n m => x_sub (hy n m) (hq m)) (fun m => ?_) hZero
    obtain ⟨D, _, hMoment⟩ := orbit_moment_bounds hInput (m + 1)
    refine ⟨Real.sqrt c.hbar * D + xNorm m (q t), fun n => ?_⟩
    exact (xNorm_sub_le_add (hy n m) (hq m)).trans
      (add_le_add ((hEnergy n m).2.trans
        (mul_le_mul_of_nonneg_left (hMoment n) (Real.sqrt_nonneg _))) le_rfl)
  apply orbit_tracking_undo A hL hl hx hv
  rw [← hCentre]
  exact hOrders 2

end QG.Scalar.Dynamics.Einstein
