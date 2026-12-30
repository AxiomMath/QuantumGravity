import QG.Scalar.Fields.Probes.Moments.ResponseInitialActiveClock
import QG.Scalar.Fields.Probes.Moments.ResponseInitialRegisteredSecond
import QG.Scalar.Fields.Probes.Moments.ResponseInitialRegisteredExtraction
import QG.Scalar.BlackHoles.Binding.Vacancies.RegisteredBindingRows

/-! Both active clock legs on the common registered Fock carrier. -/

noncomputable section

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Approximation QG.Boson QG.Recognition QG.Spectral
open QG.Canonical.BH.IdleLaw (Live Feed)
open QG.Scalar.Binding QG.Scalar.Microscopic QG.Scalar.Integration
open RadialEmissionBank (PhysicalSources physicalLevels physicalLevel_reads)
open MovingShiftGraph (HeadBand)
open private response_placedClock_support from QG.Scalar.Fields.Probes.Moments.ResponseInitialClockPlacement

set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 2600
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {C τ : ℝ}
  {D : BindingReserveInputs.Data (elementaryInputs c).witness radiusCalibration n C τ}
  {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
  (H : L.Bounds) (P : PrincipalFactors c) {axes : WeightedAxes} {a : ℕ → ℕ}
  (p : CutPlan (L.family H P).finalLaws axes a) (o : OperatingData completedHilbert)

local notation "F" => L.family H P
local notation "X" => finalCut F p o
local notation "f" => registeredFactors F p o
local notation "clock" => registeredPhysicalClock (L.clock P) F p o rfl

variable {w : Field (finalCut (L.family H P) p o)} {J : ℝ} {barrier : Barrier}
  {Bsys : QG.Canonical.BH.System w (registeredFactors (L.family H P) p o) J barrier}
  (A : PhysicalStationaryOpening.Family Bsys)
  (G : ∀ s : Live Bsys, Feed radiusCalibration (A.table.atKey s))
  (windows : ∀ s : Live Bsys, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
  (S : PhysicalSources (finalCut (L.family H P) p o))
  (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)

local notation "copies" => PhysicalPolygonCopyShift.copies A G windows
variable (d : QG.Canonical.BH.HighClock (finalCut (L.family H P) p o)
  (registeredFactors (L.family H P) p o) J)

include actions in
/-- Both active inverse-clock legs at the installed head bins.
The price uses the common bank and the depth-zero outgoing placement. -/
theorem response_registered_initial_active_clock
    (gen : L.generators.generators = PhysicalAdmittedDepths.generators copies)
    (reserve : ∀ j, (S.source (false, j)).space = (O.Q j).range)
    (head : O.Q = (RegisteredClockBlocks.ofClock (L.family H P) p o d).Q P.placement.map)
    {K : QG.Canonical.ClockEntry.Bins} (bins : RegisteredClockBlocks.ActiveBins d K)
    (floor : 12 ≤ r d.s.floor) (hτ : τ ≤ 1 / 2)
    (radial : ∀ j v,
      (EmissionBanks.depthPatch (elementaryInputs c).witness (true, j) 0).reads v →
        P.placement.map v = v) :
    ∃ K ≥ (0 : ℝ), ∀ (v y : completedHilbert.E),
      let pre := (f).regular.symm ((f).particle.symm v)
      let u := (f).binding.symm ((f).placement.symm pre)
      Graph ((X).F.energy.power (23/15)) pre y →
      ∃ uClock, HasSum (fun j => (PhysicalClockFactor.block (clock) j).activeProjection u) uClock ∧
        let out := (f).emission.symm ((f).occupied.symm ((f).clockRotation uClock))
        ∃ z m, Graph ((completedSectors.fock c.hbar).energy.power (1/2)) out z ∧
          ResponseMomentGraph completedSectors 2 out m ∧ ‖z‖ + ‖m‖ ≤ K * ‖y‖ := by
  let R := PhysicalBindingFactor.rows D (F) p o
  let H' : MovingPhysicalLevels.Heads (X) O.Q :=
    ⟨O.heads.project, O.heads.apart, O.heads.positiveNumber, O.heads.recoil,
      O.heads.momentum, O.heads.sign, O.heads.mate, O.heads.rotation⟩
  have hOcc (j : ℕ) (v : completedHilbert.E) :
      (f).occupied.symm (PhysicalClockFactor.Q (clock) j v) =
        (OccupiedColumn.Reserve.column (.original R) O.analyse O.budget H' j).second v := by
    change O.occupied.map.symm (O.Q j v) = _
    have h := OccupiedColumn.inverse D O.analyse O.budget O.heads O.actions
      O.covariance O.lateApart j v
    exact h
  have hRot : (f).clockRotation = PhysicalClockFactor.unitary (clock) :=
    (registeredPhysicalClock_unitary (L.clock P) (F) p o rfl).symm
  have hEmit : (f).emission = RadialEmissionBank.factorUnitary
      (registeredPhysicalEmission L.bank (F) p o) :=
    (registeredPhysicalEmission_unitary L.bank (F) p o).symm
  have hQ := response_registered_clock_full L H P p o d head
  let band : HeadBand (X) (fun j v => (f).placement ((f).binding
      (PhysicalClockFactor.Q (clock) j v))) r :=
    ⟨1/4, 4, by norm_num, by norm_num,
      response_placedClock_support (clock) d hQ
        (response_registered_clock_cutPut_band d bins floor)⟩
  have hRadial j (v : completedHilbert.E) :
      (f).placement ((f).binding ((physicalLevels
        (registeredPhysicalSources L.sources (F) p o) true).level 0 j v)) =
      (physicalLevels (registeredPhysicalSources L.sources (F) p o) true).level 0 j v := by
    rw [registeredPhysicalSources_levels]
    change P.placement.map ((PhysicalBindingFactor.bind D).map
      ((physicalLevels L.sources true).level 0 j v)) = _
    have hb : (PhysicalBindingFactor.bind D).map ((physicalLevels L.sources true).level 0 j v) =
        (physicalLevels L.sources true).level 0 j v :=
      RegisteredEmission.binding_radial D L.sources true 0 j v
    exact (congrArg P.placement.map hb).trans
      (radial j _ (physicalLevel_reads L.sources true 0 j v))
  have hF : (X).F = completedSectors.fock c.hbar := rfl
  refine response_initial_placed_active_clock_mixed_graph
    A G windows S actions (clock) ?_ completedSectors hF (.original R)
    O.analyse O.budget H' hOcc hτ hRot hEmit band hRadial
  intro j v
  exact response_registered_second_dyad L (F) p o A G windows S actions P gen reserve j v

end QG.Scalar.Fields
