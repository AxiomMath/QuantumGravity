import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitFit
import QG.Scalar.Dynamics.Einstein.Transport.OrbitUndoFit

/-! Convergence of the fitted exit after undoing the physical shear. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (xNorm_add_le xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order x_sub xNorm_sub_le_add)
open QG.Scalar.Laboratory (newton_energy_label)
open private orbit_moment_bounds from QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels

set_option autoImplicit false

/-- An order-two limit at the particle exit gives convergence at every fixed
energy order for the fitted exit after the same inverse shear. -/
theorem orbit_exit_fit {c : Constants} (A : Shear c) {L : ℕ → ℝ} {x p : ℕ → Amp} {v : Amp}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hx : BroadEntry c L (fun _ => 1) x) (hp : BroadEntry c L (fun _ => 1) p)
    (hFit : OrbitFit c L (fun n => toEnergy c (x n)) (fun n => toEnergy c (p n)))
    (hv : SmoothEnergy v)
    (hLimit : Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (p n)) - v))
      atTop (𝓝 0)) :
    ∀ m, Tendsto (fun n => xNorm m (toEnergy c (responseUndo A (L n) (x n)) - v))
      atTop (𝓝 0) := by
  let a (n : ℕ) := toEnergy c (responseUndo A (L n) (x n))
  let b (n : ℕ) := toEnergy c (responseUndo A (L n) (p n))
  have hA := orbit_bounded_input (orbit_bounded_undo A hL hl hx)
  have hB := orbit_bounded_input (orbit_bounded_undo A hL hl hp)
  have hEnergy (n m : ℕ) := newton_energy_label c m (hA.valid n) (hA.weighted n (m + 1))
  have ha (n : ℕ) : SmoothEnergy (a n) := fun m => (hEnergy n m).1
  have hb (n : ℕ) : X 2 (b n) := (newton_energy_label c 2 (hB.valid n) (hB.weighted n 3)).1
  have hClose : Tendsto (fun n => xNorm 2 (a n - b n)) atTop (𝓝 0) :=
    orbit_undo_fit A hL hl hx hp (hFit.close 2) 2
  have hTwo : Tendsto (fun n => xNorm 2 (a n - v)) atTop (𝓝 0) := by
    have hSum : Tendsto (fun n => xNorm 2 (a n - b n) + xNorm 2 (b n - v)) atTop (𝓝 0) := by
      simpa only [add_zero] using hClose.add hLimit
    refine squeeze_zero (fun n => xNorm_nonneg 2 (a n - v)) (fun n => ?_) hSum
    simpa only [sub_add_sub_cancel] using xNorm_add_le (x_sub (ha n 2) (hb n)) (x_sub (hb n) (hv 2))
  have hSmooth (n : ℕ) : SmoothEnergy (a n - v) := fun m => x_sub (ha n m) (hv m)
  have hZero : Tendsto (fun n => normAmp (a n - v)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => (amplitude_norm_of_order (hSmooth n 2)).2)
      hTwo
  refine xNorm_tendsto_zero_of_normAmp hSmooth (fun m => ?_) hZero
  obtain ⟨D, _, hMoment⟩ := orbit_moment_bounds hA (m + 1)
  refine ⟨Real.sqrt c.hbar * D + xNorm m v, fun n => ?_⟩
  exact (xNorm_sub_le_add (ha n m) (hv m)).trans
    (add_le_add ((hEnergy n m).2.trans
      (mul_le_mul_of_nonneg_left (hMoment n) (Real.sqrt_nonneg _))) le_rfl)

end QG.Scalar.Dynamics.Einstein
