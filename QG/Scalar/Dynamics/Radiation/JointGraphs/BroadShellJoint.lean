import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellFamily

/-! The physical ordered second coefficient, realized on the joint
core before any choice of graph order. -/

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
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE


variable {δ a l : ℝ} {j i : ℕ} {f y : Amp}

/-- Conjugate each nonconstant coefficient to the common core, preserving
the order in both positions of the physical sandwich. -/
def BroadNearJoint (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j i : ℕ) (hl : 1 ≤ l) (hf : Amplitude f) (Y : EndJ) : Prop :=
  let s := idealColourCutRadius w i
  let u := w.J i
  let χ := newtonColourLogFactor δ a u
  let ψ := newtonColourAffineFactor δ u
  let x := newtonProfileCentre c l (r j) (1/s) f
  let z := newtonProfileCentre c l (r j) (u^32/s) f
  ∃ A R B S T Q : EndJ,
    BroadCharge c l (r j) (1/s) f A R ∧ BroadCharge c l (r j) (u^32/s) f B S ∧
    BroadLine c (newtonCubicVelocity C w i hl hf) T ∧ BroadKernel C w i hl hf Q ∧
    Y = newtonCubicSecond (χ x*ψ z) (newtonCubicScalar C w i l f/l^2)
      (broadProfileFirst χ ψ x z R S) (broadProfileSecond χ ψ x z A R B S)
      (newtonCubicLine c l T) Q

theorem broad_near_joint_family (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hδ : 0 < δ) (ha : 0 < a) (j i : ℕ) (hl : 1 ≤ l)
    {I : Set ℝ} (hI : IsCompact I) {y : ℝ → Amp}
    (hy : ∀ s ∈ I, SmoothEnergy (y s)) (hf : ∀ s, Amplitude (toAmp c (y s)))
    (hc : ContinuousOn (fun s => ampLp (toAmp c (y s))) I) :
    ∃ Y : ℝ → EndJ, (∀ s ∈ I, BroadNearJoint C w δ a j i hl (hf s) (Y s)) ∧
      BroadRegular Jc I 3 Y := by
  let d := idealColourCutRadius w i
  let u := w.J i
  let χ := newtonColourLogFactor δ a u
  let ψ := newtonColourAffineFactor δ u
  let x (s : ℝ) := newtonProfileCentre c l (r j) (1/d) (toAmp c (y s))
  let z (s : ℝ) := newtonProfileCentre c l (r j) (u^32/d) (toAmp c (y s))
  let α (s : ℝ) := newtonCubicScalar C w i l (toAmp c (y s))/l^2
  obtain ⟨A,R,hR,hA,hR',hRP⟩ := broad_charge_family c l (r j) (1/d) hI hy hf hc
  obtain ⟨B,S,hS,hB,hS',hSP⟩ := broad_charge_family c l (r j) (u^32/d) hI hy hf hc
  obtain ⟨hα,hVel⟩ := broad_shell_continuous C w hl i hf hc
  obtain ⟨_,_,hv⟩ := broad_velocity_weight C w
  obtain ⟨T,hT,hT',hTP⟩ := broad_line_family c hI
    (fun s _ => (hv hl i 0 (hf s)).1) (fun s _ m => (hv hl i m (hf s)).2.1) hVel
  obtain ⟨Q,hQ,hQ'⟩ := broad_kernel_family C w hl i hI hy hf hc
  have hu : 2 ≤ u := le_trans (by norm_num) (w.stage i).1
  obtain ⟨hχ,hψ⟩ := newtonColourFactor_smooth hδ ha hu
  have hX : ContinuousOn x I := (broad_charge_continuous c l (r j) (1/d) hf hc).1
  have hZ : ContinuousOn z I := (broad_charge_continuous c l (r j) (u^32/d) hf hc).1
  have hP : ContinuousOn α I := hα.div_const _
  have hPrice := broad_second_continuous (completedSectors.joint_nonnegative c.quantum zero_le_one)
    hI (hχ.of_le (by simp)) (hψ.of_le (by simp)) hX hZ hP (-c.hbar/l) A B R S T Q
    hA hB hR' hS' hT' hRP hSP hTP hQ'
  exact ⟨_,fun s hs => ⟨A,R s,B,S s,T s,Q s,hR s hs,hS s hs,hT s hs,hQ s hs,rfl⟩,hPrice⟩

end QG.Scalar.Dynamics.Radiation
