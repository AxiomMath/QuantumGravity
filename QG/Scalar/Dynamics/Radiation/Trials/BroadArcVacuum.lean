import QG.Scalar.Dynamics.Radiation.Trials.BroadArcVariation
import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourFromCentre

/-! Vacuum expansion for the signed physical rotation with both endpoint labels. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {δ a t : ℝ} {j : ℕ → ℕ} {b : Bool} {L : ℕ → ℝ}
    {y g : ℕ → ℝ → Amp} {α : ℕ → ℝ → ℝ} {V : ℕ → ℝ → ℝ → Auto}
    {G : ℕ → Spectrum completedHilbert} {W : ℕ → ℝ → Auto}

/-- The quadratic flow transports the incident column, the generator
comparison supplies the correction, and the fitted tangent labels the
leading term after the common phase has been restored. -/
theorem broad_arc_vacuum {A : ℕ → ℝ → EndJ} (hL : Tendsto L atTop atTop)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C w δ a (j n) b (L n) t (y n) (g n) (α n))
    (hA : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, BroadQuadraticLift C w δ a (j n) b (L n)
      (y n s) (g n s) (α n s) (A n s))
    (hV : BroadJointFlow Jc L t (-1/c.hbar) A V) (hW : ∀ n, Stone (G n) (W n))
    (hD : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 t) →
      BroadJointDefect C w δ a j b L (fun n => y n (q n)) G)
    (hT : FittedTangentAt completedSectors (fun n => V n 0 t) atTop) :
    BroadVacuumTransfer (base c) completedSectors L (fun n => broadLabel c (L n) (y n) 0)
      (fun n => broadLabel c (L n) (y n) t) (fun n => W n ((-1/c.hbar)*t)) := by
  choose! θ hθ using fun n (h : BroadColourCentre C w δ a (j n) b (L n) t
    (y n) (g n) (α n)) => h.phase
  have hPhase := hc.mono hθ
  have hArc := broad_arc_variation hL hc hPhase hA hV hW hD
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hExp := hArc.expansion hJ hL (r := fun _ => 0) (s := fun _ => t)
    (fun _ => left_mem_uIcc) (fun _ => right_mem_uIcc)
  have hUnit : ∀ n, ‖cis (θ n t)‖ = 1 := fun _ => Complex.norm_exp_I_mul_ofReal _
  apply (hV.vacuum (x := base c) hT hExp hUnit).congr
  exact hPhase.mono fun n h => broad_arc_exit (c := c) (y := y n) (l := L n) (t := t)
    h.1 (W n)

end QG.Scalar.Dynamics.Radiation
