import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadHamiltonian
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadBanded
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadBinomial
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJointSupport
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadLocalScale
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadLocalComm
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadLocalJoint

/-! Joint domain and free marginal estimates for the same registered
undisplaced local rotation. Only the marginal estimate must be uniform
in the dilation for the large energy ball. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {η : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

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

theorem broad_scaled_graph {l : ℝ} (hl : 0 < l) {p : ℝ} {v y : completedHilbert.E}
    (h : Graph ((Ec).power p) v y) :
    let S := completedSectors
    Graph ((S.fock (l*c.hbar)).energy.power p) (S.scaling l v) (S.scaling l y) := by
  intro S
  let U := S.scaling l
  let E := (S.fock c.hbar).energy
  have hm : Measurable (fun x : ℝ => l*x) := measurable_const.mul measurable_id
  let B := (marginal E hm).spectral
  have hLaw (u : completedHilbert.E) : E.law (U.symm u) = B.law u :=
    moving_free_energy_dilation_law c S hl u
  apply (pulse_scaled_energy_graph S c l p (U v) (U y)).mpr
  apply (marginalGraph E hm (powerMeas p) (U v) (U y)).mp
  apply (transferGraph hLaw (powerMeas p) (U v) (U y)).mpr
  rw [U.symm_apply_apply,U.symm_apply_apply]
  exact h

theorem broad_scaled_cap {l : ℝ} (hl : 0 < l) {v : completedHilbert.E} {n : ℕ}
    (h : (Jc).P (Iic (n:ℝ)) v = v) :
    let S := completedSectors
    let x := S.scaling l v
    finiteCount (base c) n x ∧ (S.fock (l*c.hbar)).energy.P (Iic (n:ℝ)) x = x := by
  intro S x
  have hJ : (S.jointEnergy (l*c.hbar) 1).P (Iic (n:ℝ)) x = x :=
    (newton_cubic_joint_cap_dilation S hl _ _).trans (congrArg (S.scaling l) h)
  refine ⟨newton_cubic_joint_number_cap S c hl.le hJ,?_⟩
  simpa only [div_one] using newton_cubic_joint_free_cap S (h := l*c.hbar) (L := 1)
    zero_lt_one (by simpa only [one_mul] using hJ)

/-- Read the actual graph in the scaled frame. -/
def BroadLocalOperator (G : QG.Scalar.Laboratory.NewtonLocalGroup c) (l : ℝ) (T : EndJ) : Prop :=
  let U := completedSectors.scaling l
  ∀ v, Graph G.generator.operator (U v.1) (U (T v).1)

theorem broad_local_hamiltonian (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (b : Bool) {l : ℝ} (hl : 0 < l) (I : Set ℝ) :
    ∃ T : EndJ, BroadLocalOperator (F b) l T ∧ BroadHamiltonian Jc I (fun _ => T) := by
  let S := completedSectors
  let U := S.scaling l
  let G := (F b).generator
  obtain ⟨hd,K,hK,h⟩ := broad_local_joint hF b hl
  obtain ⟨T,hT,hPrice,hForm⟩ :=
    broad_banded (S.joint_nonnegative c.quantum zero_le_one) G U hd hK h
  refine ⟨T,hT,⟨?_,fun _ => continuousOn_const,?_,?_⟩⟩
  · intro s _ u v
    change ⟪(T u).1,v.1⟫_ℂ = ⟪u.1,(T v).1⟫_ℂ
    rw [← U.inner_map_map (T u).1 v.1,← U.inner_map_map u.1 (T v).1]
    exact symmetricPair (symmetricOfSelfAdjoint (G.real id measurable_id)) (hT u) (hT v)
  · intro m
    obtain ⟨C,hC,hM⟩ := hPrice m
    exact ⟨C,hC,fun _ _ => hM⟩
  · intro p hp
    obtain ⟨C,hC,hP⟩ := hForm p hp
    exact ⟨C,hC,fun _ _ _ v hv => hP v hv⟩

/-- The full local operator has an energy-only form price on the joint
cut. The same constant works at every positive dilation. -/
theorem broad_local_energy (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (b : Bool) (p : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ {l : ℝ}, 0 < l → ∀ {T : EndJ}, BroadLocalOperator (F b) l T →
      BroadImaginary Jc Ec p T M := by
  obtain ⟨M,hM,comm⟩ := broad_local_comm hF b p
  refine ⟨M,hM,?_⟩
  intro l hl T hT n v hv y z hy hz
  let S := completedSectors
  let U := S.scaling l
  obtain ⟨hN,hE⟩ := broad_scaled_cap hl hv
  have h := broad_binomial (S.energyScale (mul_pos hl c.quantum)).nonnegative
    (Nat.cast_nonneg n) hE (broad_scaled_graph hl hy) (broad_scaled_graph hl hz)
    (comm hl hN (hT v))
  rw [U.inner_map_map,U.norm_map] at h
  exact h

end QG.Scalar.Dynamics.Radiation
