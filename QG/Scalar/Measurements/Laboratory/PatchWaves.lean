import QG.Scalar.Measurements.Laboratory.PatchInsert
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInstallation
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletionGraph
import QG.Scalar.Fields.Occupation.SpatialEnergy
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFeedProduct

/-! Normalized kinetic support of the inserted laboratory columns. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Boson

namespace QG.Scalar.Measurements.Laboratory.Patches

open Canonical.RadialDelay (UpperMesh)
open Canonical.BodyPlacement (Supported)
open QG.Scalar.Binding.BindingPhysicalInsert (embedding)
open QG.Scalar.Binding.BindingPhysicalSource (SourceAtRadius)

set_option autoImplicit false

variable {c : Constants} {x : Realized c}
  (M : UpperMesh) (a : ℕ × ℕ) (ha : 20 ≤ M.edge a.2) (Q : SourceAtRadius (x := x) 2)

/-- In normalized energy units the inserted column is fixed by the upper
cell projection. -/
theorem kinetic (v : Q.space) :
    (QG.Scalar.Binding.normalizedOrdinaryKinetic x).P (M.cell a.2) (embedding (plans M a ha) Q v) =
      embedding (plans M a ha) Q v := by
  rw [QG.Scalar.Binding.BindingInstallation.normalized_energy_event]
  simpa only [QG.Scalar.Binding.BindingCompletionGraph.insertion_energy_eq] using energy M a ha Q v

/-- The inserted waves occupy sectors five and six in their designated upper cell. -/
theorem waves (v : Q.space) :
    Supported x (embedding (plans M a ha) Q v) (fun n k _ =>
      (n = 5 ∨ n = 6) ∧ Body.energy c k ∈ M.cell a.2) := by
  let w := embedding (plans M a ha) Q v
  let D := (fun e : ℝ => e / c.mass) ⁻¹' M.cell a.2
  have hD : MeasurableSet D := (measurable_id.div_const c.mass) measurableSet_Ico
  have hFix := kinetic M a ha Q v
  rw [QG.Scalar.Binding.BindingInstallation.normalized_energy_event] at hFix
  change x.F.energy.P D w = w at hFix
  rw [x.F.totalEnergy D hD] at hFix
  have hRead := reads M a ha Q v
  intro n
  by_cases hCount : n = 5 ∨ n = 6
  · filter_upwards [x.F.particles (Prod.fst ⁻¹' D) (measurable_fst hD) n w] with k hk σ hNonzero
    refine ⟨hCount, ?_⟩
    have hCell : freeTotal c.hbar k ∈ Prod.fst ⁻¹' D := by
      by_contra hOut
      rw [hFix, ite_eq_right hOut] at hk
      exact hNonzero (congrFun hk σ)
    change (freeTotal c.hbar k).1 / c.mass ∈ M.cell a.2 at hCell
    simpa only [Fields.freeTotal_div_mass, Body.energy, sumEnergy, id_eq] using hCell
  · have h5 : n ≠ 5 := fun h => hCount (Or.inl h)
    have h6 : n ≠ 6 := fun h => hCount (Or.inr h)
    filter_upwards [hRead.1 n h5 h6] with k hk σ hNonzero
    exact (hNonzero (congrFun hk σ)).elim

theorem supported_sum {test : ∀ n, Shell n → Spins n → Prop}
    (s : Finset ℕ) (z : ℕ → x.H.E) (h : ∀ i ∈ s, Supported x (z i) test) :
    Supported x (∑ i ∈ s, z i) test :=
  QG.Scalar.Microscopic.PhysicalOrderedFeedProduct.supported_sum h

end QG.Scalar.Measurements.Laboratory.Patches
