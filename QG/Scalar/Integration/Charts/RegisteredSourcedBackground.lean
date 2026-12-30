import QG.Scalar.Integration.Charts.Background
import QG.Scalar.Integration.Experiments.RegisteredSlab
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Threshold
import QG.Scalar.Fields.Reconstruction.SourcedEinsteinLimit
import QG.Scalar.Fields.Operators.Registered

/-! A single signed evolution and tangent before the factor choices.
The prescribed radius sets the clock threshold in advance. -/

noncomputable section

open Filter

namespace QG.Scalar.Integration
open ScalarModel Witness Boson QG.Approximation QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 2048

namespace RegisteredSlab
variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

/-- The stress test uses D.P on its original stationary branch at every
installed field. Only the marked field readings enter here. -/
theorem readings
    (hRms : ∀ U, Canonical.GoodFamily D.e U → ∀ f, Probe c f → ∀ δ > 0,
      ∀ᶠ L in atTop, ∀ d ∈ U, Fields.MarkedFieldRms (Fields.field F.finalLaws p o) D.e L δ d f) :
    let w := Fields.field F.finalLaws p o
    ∀ b, Canonical.Reconstruction w D.e b ∧ Canonical.StressTest w D.e b := by
  intro w b
  exact ⟨Fields.reconstruction_of_matched_hamiltonian (x := finalCut F p o) D.e w
      D.A.toHamiltonianBranch D.radius.le D.gradient D.lift hRms b,
    D.P.stressTest (x := finalCut F p o) (e := D.e) (H := D.A.toHamiltonianBranch)
      D.radius.le D.gradient D.lift D.interior w b hRms⟩

/-- Extract readings and the causal phase before supplying the energy
estimate, which quantifies over labels in the installed chart. -/
theorem consequences (hTraj : Canonical.Trajectories (Fields.field F.finalLaws p o) D.e D.S) :
    let w := Fields.field F.finalLaws p o
    (∀ b, Canonical.Reconstruction w D.e b ∧ Canonical.StressTest w D.e b) ∧
      Canonical.CausalPhase w D.e := by
  intro w
  refine ⟨D.readings F p o ?_, D.causal w D.e rfl rfl le_rfl le_rfl le_rfl D.linearizes
    (Fields.markedCharacteristics_of_trajectories w D.e D.S hTraj) D.finite⟩
  intro U hU f hf δ hδ
  exact ((hTraj.2 U hU).1 f hf δ hδ).mono fun L hL d hd =>
    Fields.markedFieldRms_of_moves w D.e (hL d hd)

theorem centres {r : ℝ} (h : D.e.bound * D.e.small ≤ r) :
    Canonical.BH.protectedCentres (Fields.field F.finalLaws p o) D.e (Barriers.threshold c r) :=
  Barriers.threshold_centres (finalCut F p o) completedSectors whiteBasis rfl
    F.finalLaws.field.1 _ _ h

end RegisteredSlab

set_option maxHeartbeats 2400000 in
/-- Choose the sourced slab on the canonical Einstein chart. The chart
is the one already fixed by the interpolating axes. On every later
registration test the *installed* field and assignment. The same tangent
and protected-centre threshold work for all of them. -/
theorem exists_registeredSourcedBackground (c : Constants)
    {r₀ cap horizon : ℝ} (hr₀ : 0 < r₀) (hcap : 0 < cap) (hhorizon : 0 < horizon) :
    let E := solveEinsteinFlow c
    ∃ (e : Canonical.Evolution (QG.Geometry.einsteinChart c)) (S : History → Tangent),
      e.flow = E.flow ∧ e.lift = E.base.lift ∧
      e.radius ≤ r₀ ∧ e.small ≤ cap ∧ e.time ≤ horizon ∧
      Canonical.Linearizes e S ∧
      (∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
      ∀ {P : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
        (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert),
        let x := finalCut F p o
        let w := Fields.field F.finalLaws p o
        Canonical.FiniteDependence (x := x) e ∧
        Canonical.BH.protectedCentres w e (Barriers.threshold c r₀) ∧
        (Canonical.Trajectories w e S → RelativeEnergy w → Canonical.Response w e →
          Canonical.EinsteinLimit w e S) := by
  intro E
  obtain ⟨D⟩ := exists_registeredSlab c hr₀ hcap hhorizon
  refine ⟨D.e, D.S, D.flow, D.lift_eq, D.radius_le, D.size_le, D.time_le,
    D.linearizes, D.bounded, ?_⟩
  intro P m F p o x w
  refine ⟨D.finite, D.centres F p o (D.e.positive.2.2.2.2.le.trans D.radius_le), ?_⟩
  intro hTraj hEnergy hResponse
  exact ⟨hTraj, hEnergy, hResponse, Fields.exists_xBasis, D.consequences F p o hTraj⟩

end QG.Scalar.Integration
