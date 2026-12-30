import QG.Scalar.Dynamics.Radiation.Profiles.BroadLeading
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadPairAction

/-! Restriction to the joint core respects every term of the ordered
Taylor coefficient. The paired Stone estimates are used on both spectra. -/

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

open private stone_graph_unique from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadUnique

variable (c) in
/-- Two realizations of one map on the joint and free cores. -/
def BroadRestriction (A : EndJ) (B : EndE) : Prop :=
  ∀ v, (A v).1 = (B (newtonJointToFree completedSectors c v)).1

namespace BroadRestriction

set_option quotPrecheck false in
local notation "ι" => newtonJointToFree completedSectors c

variable {A B : Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}
    {U V : Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy)}

theorem apply (h : BroadRestriction c A U) (v : CoreJ) : ι (A v) = U (ι v) :=
  Subtype.ext (h v)

theorem add (h : BroadRestriction c A U) (g : BroadRestriction c B V) :
    BroadRestriction c (A+B) (U+V) := by
  intro v
  simp only [LinearMap.add_apply,Submodule.coe_add,h v,g v]

theorem mul (h : BroadRestriction c A U) (g : BroadRestriction c B V) :
    BroadRestriction c (A*B) (U*V) := by
  intro v
  change (A (B v)).1 = (U (V (ι v))).1
  rw [h (B v),g.apply v]

theorem smul (h : BroadRestriction c A U) (b : ℂ) :
    BroadRestriction c (b • A) (b • U) := by
  intro v
  simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,h v]

theorem sum (I : Finset ℕ) {T : ℕ → EndJ} {W : ℕ → EndE}
    (h : ∀ i ∈ I, BroadRestriction c (T i) (W i)) :
    BroadRestriction c (∑ i ∈ I, T i) (∑ i ∈ I, W i) := by
  intro v
  rw [LinearMap.sum_apply,LinearMap.sum_apply,Submodule.coe_sum,Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi v

theorem symmetric (h : BroadRestriction c A U) (hu : LinearMap.IsSymmetric U) :
    LinearMap.IsSymmetric A := by
  intro v w
  change ⟪(A v).1,w.1⟫_ℂ = ⟪v.1,(A w).1⟫_ℂ
  rw [h v,h w]
  exact hu (ι v) (ι w)

theorem second (χ ψ : ℝ → ℝ) (x z α a : ℝ)
    {R S T Q : EndJ} {R' S' T' Q' : EndE}
    (hA : BroadRestriction c A U) (hR : BroadRestriction c R R')
    (hB : BroadRestriction c B V) (hS : BroadRestriction c S S')
    (hT : BroadRestriction c T T') (hQ : BroadRestriction c Q Q') :
    BroadRestriction c
      (newtonCubicSecond (χ x*ψ z) α (broadProfileFirst χ ψ x z R S)
        (broadProfileSecond χ ψ x z A R B S) ((a:ℂ) • T) Q)
      (newtonCubicSecond (χ x*ψ z) α (broadProfileFirst χ ψ x z R' S')
        (broadProfileSecond χ ψ x z U R' V S') ((a:ℂ) • T') Q') := by
  have hOne : BroadRestriction c 1 1 := fun _ => rfl
  have hF : BroadRestriction c (broadProfileFirst χ ψ x z R S)
      (broadProfileFirst χ ψ x z R' S') :=
    ((hOne.smul _).mul (hS.smul _)).add ((hR.smul _).mul (hOne.smul _))
  have hD : BroadRestriction c (broadProfileSecond χ ψ x z A R B S)
      (broadProfileSecond χ ψ x z U R' V S') :=
    (((hOne.smul _).mul ((hB.smul _).add ((hS.mul hS).smul _))).add
      ((hR.smul _).mul (hS.smul _))).add
        (((hA.smul _).add ((hR.mul hR).smul _)).mul (hOne.smul _))
  have hW := hT.smul (a:ℂ)
  exact ((hQ.smul _).add (((hF.mul hW).add (hW.mul hF)).smul _)).add
    (((hF.mul hF).add (hD.smul _)).smul _)

end BroadRestriction

variable (c) in
/-- A weighted Stone line realized on the joint core. -/
structure BroadLine (f : Amp) (R : EndJ) : Prop where
  amplitude : Amplitude f
  weighted : ∀ m, Amplitude (weightAmp (labelWeight m) f)
  action : ∃ X : Spectrum completedHilbert,
    Stone X (fun t => completedSectors.displacement (t • f)) ∧
    ∀ v, Graph X.operator v.1 (R v).1

theorem BroadLine.restrict {f : Amp} {R : EndJ} (h : BroadLine c f R)
    {X : Spectrum completedHilbert} (hX : Stone X (fun t => completedSectors.displacement (t • f)))
    {U : EndE} (hU : ∀ v, Graph X.operator v.1 (U v).1) :
    BroadRestriction c R U := by
  obtain ⟨Y,hY,hR⟩ := h.action
  exact fun v => stone_graph_unique hY hX (hR v) (hU (newtonJointToFree completedSectors c v))

end QG.Scalar.Dynamics.Radiation
