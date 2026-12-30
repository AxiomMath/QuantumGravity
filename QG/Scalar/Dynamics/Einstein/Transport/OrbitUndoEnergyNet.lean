import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryKick
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Einstein.Transport.OrbitParticleNet

/-! Compactness of the actual particle energy from a converging physical undo. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (xNorm_eq_of_ae xNorm_zero)

set_option autoImplicit false

/-- An order-two energy limit at the physical undo of a unit entry gives
total boundedness of the corresponding actual particle energy labels. -/
theorem orbit_undo_energy_net {c : Constants} (A : Shear c) (w : Windows)
    {L : ℕ → ℝ} {p : ℕ → Amp} {v : Amp}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hp : BroadEntry c L (fun _ => 1) p) (hv : SmoothEnergy v)
    (hLimit : Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (p n)) - v)) atTop (𝓝 0)) :
    TotallyBounded (Set.range fun n => ampLp (toEnergy c (p n))) := by
  let u (n : ℕ) := responseUndo A (L n) (p n)
  let y (n : ℕ) := toEnergy c (u n)
  have hu : BroadEntry c L (fun _ => 1) u := orbit_bounded_undo A hL hl hp
  have hy : FittedCentre c L y := (orbit_entry_labels w hL hu).1
  have hRestore (n : ℕ) :
      toEnergy c (scaleKickCentre A (L n) (toAmp c (y n))) =ᵐ[volume] toEnergy c (p n) := by
    have hKick := (scale_kick_congr A (hl n) (hy.valid n) (hu.input.valid n) (toAmp_toEnergy c (u n))).1
    rw [scale_kick_undo A (hl n) (hp.input.valid n)] at hKick
    exact hKick.mono fun k hk => congrArg (fun a : Fibre => Real.sqrt (c.hbar * ‖k‖) • a) hk
  have hFit : OrbitFit c L (fun n => toEnergy c (p n))
      (fun n => toEnergy c (scaleKickCentre A (L n) (toAmp c (y n)))) := by
    refine ⟨(orbit_entry_labels w hL hp).1, fun m => ?_⟩
    refine tendsto_const_nhds.congr fun n => ?_
    rw [xNorm_eq_of_ae m (EventuallyEq.rfl.sub (hRestore n)), sub_self, xNorm_zero]
  exact orbit_particle_net A hL hl hy (orbit_entry_energy hu) hv hLimit hFit

end QG.Scalar.Dynamics.Einstein
