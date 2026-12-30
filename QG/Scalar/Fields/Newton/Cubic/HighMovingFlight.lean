import QG.Scalar.Fields.Newton.Cubic.HighMovingCut
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFlightVacuum
import QG.Scalar.Dynamics.Radiation.Trials.BroadArcFlow

/-! The exact signed particle flight retains the cut expansion at moving dates. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (before)
open private particleFlight_lab from QG.Scalar.Dynamics.Einstein.Transport.OrbitFlightVacuum

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

local notation "Joint[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1
local notation "Auto" => Unitary completedHilbert completedHilbert

private theorem flight_eq_lab_wait {c : Constants} {σ : Comparison completedHilbert}
    (f : Factors (before c σ)) (l t : ℝ) (q p : Amp) (v : (before c σ).H.E) :
    particleFlight f completedSectors l t q p v =
      (pulseLabFrame (before c σ) completedSectors l (l • toAmp c p)).symm
        (pulseRadialWait f (l * t) (pulseLabFrame (before c σ) completedSectors l (l • toAmp c q) v)) := by
  let exitFrame := pulseLabFrame (before c σ) completedSectors l (l • toAmp c p)
  have hLab := particleFlight_lab (f := f) (S := completedSectors) rfl l t q p v
  exact ((exitFrame).symm_apply_apply _).symm.trans (congrArg (fun u => exitFrame.symm u) hLab)

/-- Restoring the endpoint phase gives the exact particle flight between
the prescribed initial label and the moving exit label. -/
theorem high_moving_flight {c : Constants} {σ : Comparison completedHilbert}
    (f : Factors (before c σ)) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {t : ℝ} {s : ℕ → ℝ} (hs : ∀ n, s n ∈ uIcc 0 t)
    {y : ℕ → ℝ → Amp} {θ : ℕ → ℝ → ℝ}
    {A : ℕ → ℝ → Module.End ℂ (movingEnergyCore Joint[c])} {V : ℕ → ℝ → ℝ → Auto}
    (hV : BroadJointFlow Joint[c] L t (-1 / c.hbar) A V)
    (hZero : ∀ᶠ n in atTop, θ n 0 = 0)
    (h : BroadVariation Joint[c] L t
      (fun n => broadArcFlow c (L n) (y n) (θ n)
        (fun q => pulseRadialWait (x := before c σ) f (-(L n * q) * c.hbar))) V)
    {R : ℕ → Tangent} (hR : ∀ᶠ n in atTop, ImplementsCut completedSectors (V n 0 (s n)) (R n)) :
    ∃ R', R' =ᶠ[atTop] R ∧ CutExpansion completedSectors c.hbar L
      (fun n => particleFlight f completedSectors (L n) (s n) (y n 0) (y n (s n))) R' := by
  let W (n : ℕ) (q : ℝ) : Auto := pulseRadialWait (x := before c σ) f (-(L n * q) * c.hbar)
  let U (n : ℕ) := broadArcFlow c (L n) (y n) (θ n) (W n)
  have hU : BroadVariation Joint[c] L t U V := h
  refine high_moving_cut c hL hs hV hU (θ := fun n => θ n (s n)) ?_ hR
  filter_upwards [hZero] with n hn
  intro v
  have hExit := broad_arc_exit (c := c) (y := y n) (l := L n) (t := s n) hn (W n) v
  have hTime : -(L n * ((-1 / c.hbar) * s n)) * c.hbar = L n * s n := by
    field_simp [c.quantum.ne']
  dsimp only [W] at hExit
  rw [hTime] at hExit
  exact hExit.trans (flight_eq_lab_wait f (L n) (s n) (y n 0) (y n (s n)) v).symm

end QG.Scalar.Fields
