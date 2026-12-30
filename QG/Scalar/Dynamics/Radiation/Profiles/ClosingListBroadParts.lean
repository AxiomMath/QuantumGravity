import QG.Scalar.Dynamics.Radiation.Profiles.BroadSandwich
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicFirst
import Mathlib.Tactic.Module

/-! Linear Stone columns and scalar parts of the contracted polynomials. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

set_option quotPrecheck false in
local notation "EnergyCore[" c "]" => movingEnergyCore (completedSectors.fock (Constants.hbar c)).energy
local notation "EndE[" c "]" => Module.End ℂ EnergyCore[c]

/-- On the common energy core, the rescaled difference has a Stone column
in direction g and a scalar part with coefficient α. -/
def BroadLinearPart (c : Constants) (P Q : EndE[c]) (α : ℝ) (g : Amp) : Prop :=
  Amplitude g ∧ ∀ v : EnergyCore[c], ∃ (A : Spectrum completedHilbert) (u : completedHilbert.E),
    Stone A (fun t => completedSectors.displacement (t • g)) ∧
      Graph A.operator v.1 u ∧
      (-1/c.hbar : ℝ) • ((P v).1 - (Q v).1) = u + α • v.1

theorem BroadLinearPart.add {c : Constants} {P₁ P₂ Q₁ Q₂ : EndE[c]}
    {α₁ α₂ : ℝ} {g₁ g₂ : Amp}
    (h₁ : BroadLinearPart c P₁ Q₁ α₁ g₁) (h₂ : BroadLinearPart c P₂ Q₂ α₂ g₂) :
    BroadLinearPart c (P₁ + P₂) (Q₁ + Q₂) (α₁ + α₂) (g₁ + g₂) := by
  obtain ⟨hg₁, h₁⟩ := h₁
  obtain ⟨hg₂, h₂⟩ := h₂
  let S := completedSectors
  have hg := amplitude_add hg₁ hg₂
  obtain ⟨A, hA⟩ := stone_exists _ (ordinary_line S hg) (ordinary_continuous S hg)
  refine ⟨hg, fun v => ?_⟩
  obtain ⟨A₁, u₁, hA₁, hu₁, hEq₁⟩ := h₁ v
  obtain ⟨A₂, u₂, hA₂, hu₂, hEq₂⟩ := h₂ v
  refine ⟨A, u₁ + u₂, hA, ordinary_graph_add S hg₁ hg₂ hA₁ hA₂ hA hu₁ hu₂, ?_⟩
  calc
    _ = (-1/c.hbar : ℝ) • ((P₁ v).1 - (Q₁ v).1) +
        (-1/c.hbar : ℝ) • ((P₂ v).1 - (Q₂ v).1) := by
      simp only [LinearMap.add_apply, Submodule.coe_add]
      module
    _ = _ := by rw [hEq₁, hEq₂]; module

theorem BroadLinearPart.sum {c : Constants} (I : Finset ℕ) {P Q : ℕ → EndE[c]}
    {α : ℕ → ℝ} {g : ℕ → Amp}
    (h : ∀ i ∈ I, BroadLinearPart c (P i) (Q i) (α i) (g i)) :
    BroadLinearPart c (∑ i ∈ I, P i) (∑ i ∈ I, Q i) (∑ i ∈ I, α i) (∑ i ∈ I, g i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    let S := completedSectors
    obtain ⟨A, hA⟩ := stone_exists _ (ordinary_line S zero_amplitude)
      (ordinary_continuous S zero_amplitude)
    refine ⟨zero_amplitude, fun v => ⟨A, 0, hA, ?_, by simp⟩⟩
    apply (hA.2 v.1 0).mp
    simpa only [smul_zero, S.displacement_zero] using hasDerivAt_const (0 : ℝ) v.1
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i I)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem broad_linear_part {c : Constants} {L α : ℝ} {W Q : EndE[c]} {g : Amp}
    (hg : Amplitude g)
    (h : ∀ v : EnergyCore[c], ∃ (A : Spectrum completedHilbert) (u : completedHilbert.E),
      Stone A (fun t => completedSectors.displacement (t • g)) ∧
        Graph A.operator v.1 u ∧ L • (W v).1 = -c.hbar • u) :
    BroadLinearPart c (broadContracted L α W Q) Q (-(L^2*α/c.hbar)) g := by
  refine ⟨hg, fun v => ?_⟩
  obtain ⟨A, u, hA, hu, hLinear⟩ := h v
  refine ⟨A, u, hA, hu, ?_⟩
  simp only [broadContracted, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Submodule.coe_add, Submodule.coe_smul_of_tower, Complex.coe_smul, add_sub_cancel_right]
  have hScalar : (-1/c.hbar : ℝ) * (L^2*α) = -(L^2*α/c.hbar) := by ring
  have hQuantum : (-1/c.hbar : ℝ) * (-c.hbar) = 1 := by field_simp [c.quantum.ne']
  rw [hLinear, smul_add, smul_smul, smul_smul, hScalar, hQuantum, one_smul]
  exact add_comm _ _

end QG.Scalar.Dynamics.Radiation
