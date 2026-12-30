import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadRestriction

/-! Uniform pair prices for the joint and the free powers, on the
same joint-core input and the same two Stone actions. -/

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

variable (c) in
/-- The ordinary anticommutator pays the product of the two label norms. -/
def BroadPairRate (E : Spectrum completedHilbert) (p : ℕ) (K : ℝ) : Prop :=
  ∀ {f g : Amp} {A B : EndJ}, BroadLine c f A → BroadLine c g B →
    BroadImaginary Jc E p (A*B+B*A)
      (K*normAmp (weightAmp (labelWeight (p+1)) f)*normAmp (weightAmp (labelWeight (p+1)) g))

variable (c) in
theorem broad_pair_rate (E : Spectrum completedHilbert) (p : ℕ)
    (hE : E = Jc ∨ E = Ec) : ∃ K ≥ (0:ℝ), BroadPairRate c E p K := by
  rcases hE with rfl | rfl
  · obtain ⟨K,hK,h⟩ := newton_cubic_pair_form completedSectors c p
    refine ⟨K,hK,?_⟩
    intro f g A B hA hB n v _ y z hy hz
    obtain ⟨X,hX,hU⟩ := hA.action
    obtain ⟨Y,hY,hV⟩ := hB.action
    exact (h hA.amplitude hB.amplitude hA.weighted hB.weighted hX hY A B hU hV v hy hz).1
  · obtain ⟨K,hK,h⟩ := broad_pair_form completedSectors c p
    refine ⟨K,hK,?_⟩
    intro f g A B hA hB n v _ y z hy hz
    obtain ⟨_,_,existsLine⟩ := broad_velocity_stone c
    obtain ⟨X,U,hX,hU,_⟩ := existsLine hA.amplitude hA.weighted
    obtain ⟨Y,V,hY,hV,_⟩ := existsLine hB.amplitude hB.weighted
    have h₁ := hA.restrict hX hU
    have h₂ := hB.restrict hY hV
    rw [((h₁.mul h₂).add (h₂.mul h₁)) v]
    exact (h hA.amplitude hB.amplitude hA.weighted hB.weighted hX hY U V hU hV
      (newtonJointToFree completedSectors c v) hy hz).1

variable {p : ℕ} {E : Spectrum completedHilbert} {K D M : ℝ} {f g : Amp}

theorem BroadPairRate.mixed {A B : EndJ} (h : BroadPairRate c E p K) (hK : 0 ≤ K)
    (hA : BroadLine c f A) (hB : BroadLine c g B)
    (hD : normAmp (weightAmp (labelWeight (p+1)) f) ≤ D)
    (hM : normAmp (weightAmp (labelWeight (p+1)) g) ≤ M) :
    BroadImaginary Jc E p (A*B+B*A) (K*D*M) :=
  (h hA hB).mono (mul_le_mul (mul_le_mul_of_nonneg_left hD hK) hM (Real.sqrt_nonneg _)
    (mul_nonneg hK ((Real.sqrt_nonneg _).trans hD)))

theorem BroadPairRate.commuting {A B : EndJ} (h : BroadPairRate c E p K) (hK : 0 ≤ K)
    (hA : BroadLine c f A) (hB : BroadLine c g B)
    (hD : normAmp (weightAmp (labelWeight (p+1)) f) ≤ D)
    (hD' : normAmp (weightAmp (labelWeight (p+1)) g) ≤ D)
    (hComm : A*B = B*A) :
    BroadImaginary Jc E p (A*B) (K*D^2) := by
  intro n v hv y z hy hz
  have hp := h.mixed hK hA hB hD hD' n v hv y z hy hz
  rw [← hComm,LinearMap.add_apply,Submodule.coe_add,inner_add_right,Complex.add_im,
    ← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc K D D,← pow_two] at hp
  exact le_trans (by linarith only [abs_nonneg (⟪z,((A*B) v).1⟫_ℂ).im]) hp

end QG.Scalar.Dynamics.Radiation
