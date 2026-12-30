import QG.ScalarModel.Laboratory
import QG.Canonical.Evolution
import QG.Canonical.PhaseTrace
import QG.Canonical.Slab
import QG.Canonical.StressBalls
import QG.Canonical.ModePrice
import QG.Canonical.GlobalSlab
import QG.Canonical.AppliedStress

/-! Volume III · The first-order carrier equations and the stress comparison on the two
laboratory histories. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section LabGeometry
variable {c : Constants} {x : Realized c}

def solvesCarrier (c : Constants) (Q : ℝ) (u : CarrierData) (A : ℝ → Aux)
    (Z : ℝ → Development) : Prop :=
  ∀ t, ∃ y, SmoothEnergy y ∧ (∀ i, position y i = alongCarrier Q t (u.q i) ∧
    velocity y i = alongCarrier Q t (u.p i)) ∧
    Energy.Stationary c y 0 (A t) ∧ developsFrom (Z t) (-1) c y (A t)

def CarrierEstimates (c : Constants) (S Q B δ t : ℝ) (u v : CarrierData)
    (Z Z' : ℝ → Development) : Prop :=
  let b := weakScale S
  let ε := S ^ (-1+δ)
  CarrierInput S Q B u ∧ RestartInput S δ v ∧ ∃ A A',
    solvesCarrier c Q u A Z ∧ auxPrice Q 12 A (B*b^2) ∧ auxPrice Q 20 A' (b^3*S^δ) ∧
    ∀ θ, Lab.GlobalSlab c (Z θ) (Set.Icc (-2) 5) S B ε ∧
      Reopened c v (Z θ) (Z' θ) t (A' θ) ∧ Lab.GlobalSlab c (Z' θ) (Set.Icc t 5) S B ε ∧
      Lab.flights c S B δ t (Z θ) (Z' θ) ∧ ε < 1

end LabGeometry

section Laboratory
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

namespace Lab
open QG.ScalarModel.Lab

def comparison (T : Installation w ι) (R : Smoothing) (j n : ℕ) (A outer C η δ : ℝ) :=
  let S := physicalS j
  let Q := S * carrier j
  let b := S*c.length
  ∀ s t, |t - offer s S n| ≤ 0.01*cell S n →
    ∀ u v, CarrierInput S Q A u → RestartInput S η v →
      ∃ Z Z', CarrierEstimates c S Q C δ (t/S) u v Z Z' ∧
        ∀ θ,
          ∃ before : AppliedStress.History x R C (cell S n*c.length)
            (Set.Icc (-b) (t*c.length)) (fun p => (Z θ).1 (b⁻¹ • p)),
          ∃ after : AppliedStress.History x R C (cell S n*c.length)
            (Set.Icc (t*c.length) (4*b)) (fun p => (Z' θ).1 (b⁻¹ • p)),
          before.book ∧ after.book ∧
          (∀ a ∈ Set.Icc (-S) t, ∃ ρ,
            Reduced (waitMap x ((a+S)*c.length)) (T.install s) ρ ∧
              before.Resolved S outer δ a ρ) ∧
          ∀ input ∈ allowed, ∀ a ∈ Set.Icc t (terminal s S n .second + window S n),
            ∃ ρ, Reduced ((T.openAt s t).localOutput (a-t)) input ρ ∧
              after.Resolved S outer δ a ρ

end Lab

end Laboratory

end QG.Canonical
