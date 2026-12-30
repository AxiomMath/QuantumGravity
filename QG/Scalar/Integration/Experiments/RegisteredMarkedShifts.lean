import QG.Scalar.Integration.Experiments.RegisteredMarkedFamily
import QG.Scalar.Integration.Placement.RegisteredPhysicalShifts
import QG.Scalar.Integration.Emission.RegisteredReserveProtection

/-! The marked reserve supplies actions and shift inputs on its registered physical clock. -/

noncomputable section

namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open QG.Scalar.Binding.PrivateBinding (bind)
open QG.Scalar.Microscopic.RadialEmissionBank (physicalLevels physicalLevel_reads)
open QG.Scalar.Microscopic.PhysicalClockFactor (Actions ShiftInputs)
open RegisteredEmission (admitted_level_fixed across)

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n}
    {O : RegisteredReserveInputs (.marked T)} (L : Opening O)
    (H : L.Bounds) (P : PrincipalFactors c) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m) (o : OperatingData completedHilbert)

local notation "F" => L.family H P
local notation "A" => registeredPhysicalClock (L.clock P) F p o rfl
local notation "D" => QG.Scalar.Binding.OccupiedReserve.marked T

/-- The marked clock retains its angular and occupied action laws after registration. -/
theorem installedActions : Actions A where
  second j := registeredCovariance F p o (L.secondActions P H.admitted j)
  cosine j := by
    rw [(registeredPhysicalClock_trig (L.clock P) F p o rfl j).1]
    exact registeredCovariance F p o (H.cosine j)
  sine j := by
    rw [(registeredPhysicalClock_trig (L.clock P) F p o rfl j).2]
    exact registeredCovariance F p o (H.sine j)
  occupiedMomentum := O.momentum

private theorem earlier
    (hPlacement : ∀ d i u, u ∈ L.generators.generators d i → P.placement.map u = u)
    (hRadial : ∀ out i d v,
      (QG.Scalar.Microscopic.EmissionBanks.depthPatch (elementaryInputs c).witness (out, i) d).reads v →
        P.placement.map v = v)
    (hApart : ∀ j d i u, u ∈ L.generators.generators d i → O.Q j u = 0)
    (U : Unitary completedHilbert completedHilbert)
    (hU : U ∈ [P.placement.map, (bind T).map, O.occupied.map])
    (k j : ℕ) (v : completedHilbert.E) :
    (∀ side, U (L.bank.source.level k (j, side) v) = L.bank.source.level k (j, side) v) ∧
      U ((physicalLevels L.sources true).level k j v) = (physicalLevels L.sources true).level k j v := by
  have hr (out : Bool) := hRadial out j k _ (physicalLevel_reads L.sources out k j v)
  have hb (out : Bool) := RegisteredEmission.Reserve.binding_radial T L.sources out k j v
  have ho (out : Bool) := RegisteredEmission.Reserve.occupied_radial (D) O.analyse O.budget
    O.heads O.actions O.covariance O.lateApart O.scalar L.sources out k j v
  have hm : U = P.placement.map ∨ U = (bind T).map ∨ U = O.occupied.map :=
    (List.mem_cons.mp hU).imp_right fun h => (List.mem_cons.mp h).imp_right List.mem_singleton.mp
  rcases hm with rfl | rfl | rfl
  · refine ⟨?_, hr true⟩
    intro side
    cases side
    · rw [L.bank.defectLevel]
      exact hr false
    · exact admitted_level_fixed L.generators k j (hPlacement k j) v
  · refine ⟨?_, hb true⟩
    intro side
    cases side
    · rw [L.bank.defectLevel]
      exact hb false
    · exact RegisteredEmission.Reserve.binding_admitted T L.generators k j v
  · refine ⟨?_, ho true⟩
    intro side
    cases side
    · rw [L.bank.defectLevel]
      exact ho false
    · exact RegisteredEmission.Reserve.occupied_admitted L.generators (D) O.analyse O.budget
        O.heads O.actions O.covariance O.lateApart k j (fun i => hApart i k j) v

/-- The marked binding and occupied factors preserve the admitted and radial levels
on the same clock used for placement. -/
theorem shifts
    (hPlacement : ∀ d i u, u ∈ L.generators.generators d i → P.placement.map u = u)
    (hRadial : ∀ out i d v,
      (QG.Scalar.Microscopic.EmissionBanks.depthPatch (elementaryInputs c).witness (out, i) d).reads v →
        P.placement.map v = v)
    (hApart : ∀ j d i u, u ∈ L.generators.generators d i → O.Q j u = 0) :
    ShiftInputs A where
  admittedRules j := registeredCovariance F p o (H.admitted j)
  defectRules j := registeredCovariance F p o (L.reserveActions P j)
  secondRules j := registeredCovariance F p o (L.secondActions P H.admitted j)
  defectHead j := (L.heads P j).2.2.1
  clockHead j := (L.heads P j).2.2.2
  clockAcross k j l m := by
    rw [registeredPhysicalSources_levels L.sources F p o true]
    exact across L.generators k j l m
  targetHead j := by
    rw [registeredPhysicalSources_levels L.sources F p o true]
    exact registeredEmissionTarget L.bank j (L.onDyad j)
  earlier := by
    intro U hU k j v
    rw [registeredPhysicalSources_levels L.sources F p o true]
    exact L.earlier P hPlacement hRadial hApart U hU k j v

end QG.Scalar.Integration.Marked.Opening
