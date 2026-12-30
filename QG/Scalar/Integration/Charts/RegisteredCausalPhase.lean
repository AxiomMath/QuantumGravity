import QG.Scalar.Integration.Charts.Background
import QG.Scalar.Integration.Charts.CommonEinsteinSlab
import QG.Scalar.Integration.Operations.EmptyWaitPhase
import QG.Scalar.Integration.Charts.SlabFiniteDependence
import QG.Scalar.Fields.Operators.Registered
import QG.Scalar.Fields.Peierls.WaitPeierlsRealization

/-! The signed phase and finite dependence on one registered Einstein background. -/

noncomputable section

open Set

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation QG.Scalar.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

/-- Choose the common background before testing any histories or sources. The trajectories
on that exact background give the complete causal phase clause. The zero-duration wait uses
its exact empty palindrome. -/
theorem registeredBackgroundWithCausalPhase :
    let E := solveEinsteinFlow c
    let w := Fields.field F.finalLaws p o
    ∃ e : Canonical.Background (finalCut F p o), e.flow = E.flow ∧ e.lift = E.base.lift ∧
      Canonical.FiniteDependence e ∧ ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        (∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
        (Canonical.Trajectories w e S → Canonical.CausalPhase w e) := by
  intro E w
  obtain ⟨r, hr, _, d, hd, _, τ, hτ, _, hPhase⟩ := Fields.EinsteinFlow.wait_phase_of_characteristics E
  obtain ⟨A, hFlowA, hBaseA, hRA, hDA, hTA⟩ := exists_einsteinFlow_on_commonSlab E hr hd hτ
  obtain ⟨e, hf, hl, heR, heD, heT, ⟨S, hS, hBound⟩, hFinite⟩ :=
    backgroundWithFiniteDependence_onSlab A (finalCut F p o) (finalCut_chart F p o)
  have hFlow := hf.trans hFlowA
  have hLift := hl.trans (congrArg (fun f : QG.Scalar.Geometry.Dirichlet.StationaryEnergy c => f.lift) hBaseA)
  refine ⟨e, hFlow, hLift, hFinite, S, hS, hBound, fun hTraj => ⟨hFinite, ?_⟩⟩
  intro D hD i hi g φ I J K hJ hK
  by_cases hI : I.Nonempty
  · obtain ⟨_, _, kr, ka, _, _, hkr, hka, _, _, _, _, f, h, hf, hh, hp, hCausal⟩ :=
      hPhase w e hFlow hLift (heR.le.trans hRA) (heD.trans hDA) (heT.trans hTA)
        S hS (Fields.markedCharacteristics_of_trajectories w e S hTraj) hD hi J K hJ hK hI
    exact ⟨f, h, kr, ka, hf, hh, hkr, hka, hp, hCausal⟩
  · exact causalPhase_on_emptyWait w e hI J K


/-- The same background accepts the remaining Einstein-limit readouts.
The phase holds for the very trajectories used by the limit. -/
theorem registeredBackgroundWithEinsteinLimit :
    let E := solveEinsteinFlow c
    let w := Fields.field F.finalLaws p o
    ∃ e : Canonical.Background (finalCut F p o), e.flow = E.flow ∧ e.lift = E.base.lift ∧
      Canonical.FiniteDependence e ∧ ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        (∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
        (Canonical.Trajectories w e S → RelativeEnergy w → Canonical.Response w e →
          (∃ b, XBasis b) → (∀ b, Canonical.Reconstruction w e b ∧ Canonical.StressTest w e b) →
          Canonical.EinsteinLimit w e S) := by
  obtain ⟨e, hFlow, hLift, hFinite, S, hS, hBound, hPhase⟩ := registeredBackgroundWithCausalPhase F p o
  exact ⟨e, hFlow, hLift, hFinite, S, hS, hBound,
    fun hTrajectories hRelative hResponse hBasis hRead =>
      ⟨hTrajectories, hRelative, hResponse, hBasis, hRead, hPhase hTrajectories⟩⟩

end QG.Scalar.Integration
