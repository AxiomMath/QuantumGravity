import QG.Scalar.Dynamics.Radiation.Trials.BroadArcFlow
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadIteration
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadRestore
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTransfer
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadTransport

/-! Restore the common endpoint phase on the laboratory radial wait. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants}

set_option quotPrecheck false in
local notation "Joint" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert

/-- Both endpoint transfers use the original laboratory wait and the
same phase on the leading map. -/
theorem high_arc_exit {σ : Comparison completedHilbert} (F : Factors (before c σ))
    {L : ℕ → ℝ} {t : ℝ} {y : ℕ → ℝ → Amp} {θ : ℕ → ℝ → ℝ}
    {A : ℕ → ℝ → Module.End ℂ (movingEnergyCore Joint)} {V : ℕ → ℝ → ℝ → Auto}
    (hL : Tendsto L atTop atTop) (hZero : ∀ᶠ n in atTop, θ n 0 = 0)
    (hV : BroadJointFlow Joint L t (-1/c.hbar) A V) :
    let W (n : ℕ) (s : ℝ) : Auto := pulseRadialWait (x := before c σ) F (-(L n*s)*c.hbar)
    let U (n : ℕ) := broadArcFlow c (L n) (y n) (θ n) (W n)
    BroadComparison (base c) L (fun n => U n 0 t) (fun n => V n 0 t) →
      BroadVariation Joint L t U V →
      let frame (n : ℕ) (s : ℝ) : Auto :=
      pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) s)
    let physical (n : ℕ) : Auto :=
      ((frame n 0).trans (pulseRadialWait (x := before c σ) F (L n*t))).trans (frame n t).symm
    BroadComparison (base c) L physical (fun n => broadPhased (V n 0 t) (θ n t)) ∧
      ForwardExpansion Joint L physical (fun n => broadPhased (V n 0 t) (θ n t)) ∧
      (FittedTangentAt completedSectors (fun n => V n 0 t) atTop →
        BroadVacuumTransfer (base c) completedSectors L (fun n => broadLabel c (L n) (y n) 0)
          (fun n => broadLabel c (L n) (y n) t) (fun n => pulseRadialWait (x := before c σ) F (L n*t))) := by
  intro W U hComparison hVariation frame physical
  have hRestore : ∀ᶠ n in atTop, ∀ v, broadPhased (U n 0 t) (θ n t) v = physical n v := by
    filter_upwards [hZero] with n hn
    intro v
    have hExit := broad_arc_exit (c := c) (y := y n) (l := L n) (t := t) hn (W n) v
    have hTime : -(L n*((-1/c.hbar)*t))*c.hbar = L n*t := by
      field_simp [c.quantum.ne']
    dsimp only [W] at hExit
    rwa [hTime] at hExit
  have hUnit (n : ℕ) : ‖cis (θ n t)‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hPhased : BroadComparison (base c) L (fun n => broadPhased (U n 0 t) (θ n t))
      (fun n => broadPhased (V n 0 t) (θ n t)) := by
    refine ⟨broad_transport_congr (θ := fun n => θ n t) hComparison.graph
      (Eventually.of_forall fun _ _ => rfl), ?_⟩
    intro ξ hξ
    obtain ⟨k, hk, hPrice⟩ := hComparison.price ξ hξ
    refine ⟨k, hk, hPrice.mono ?_⟩
    intro n hn R hR hRange v D hD hv
    change ‖cis (θ n t) • U n 0 t v - cis (θ n t) • V n 0 t v‖ ≤ _
    rw [← smul_sub, norm_smul, hUnit n, one_mul]
    exact hn hR hRange hD hv
  refine ⟨hPhased.congr hRestore (Eventually.of_forall fun _ _ => rfl), ?_⟩
  have hExpansion := hVariation.expansion (completedSectors.joint_nonnegative c.quantum zero_le_one)
    hL (r := fun _ => 0) (s := fun _ => t) (fun _ => left_mem_uIcc) (fun _ => right_mem_uIcc)
  refine ⟨?_,fun hT => (hV.vacuum (x := base c) hT hExpansion hUnit).congr hRestore⟩
  intro v hv a ha
  obtain ⟨u,hu,hErr⟩ := hExpansion.phase hUnit v hv a ha
  refine ⟨u,hu,?_⟩
  filter_upwards [hRestore,hErr] with n hn he
  rw [← hn]
  exact he

end QG.Scalar.Fields
