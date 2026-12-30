import QG.Scalar.Fields.Probes.Moments.ResponseInitialClockPlacement
import QG.Scalar.Integration.Placement.RegisteredClockShell
import QG.Scalar.Fields.Probes.Moments.ResponseInitialRegisteredPlaced

/-! The registered active bins supply the input square budget on the
literal common late clock. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Witness
open QG.Approximation

namespace QG.Scalar.Fields

open QG.Scalar.Microscopic QG.Scalar.Integration

set_option autoImplicit false
set_option maxHeartbeats 160000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C τ : ℝ}
  {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration N C τ}
  {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
  (H : L.Bounds) (P : PrincipalFactors c) {axes : WeightedAxes} {a : ℕ → ℕ}
  (p : CutPlan (L.family H P).finalLaws axes a) (o : OperatingData completedHilbert)
  {J : ℝ}

local notation "X" => finalCut (L.family H P) p o
local notation "f" => registeredFactors (L.family H P) p o
local notation "A" => registeredPhysicalClock (L.clock P) (L.family H P) p o rfl

variable (d : QG.Canonical.BH.HighClock (finalCut (L.family H P) p o)
  (registeredFactors (L.family H P) p o) J)

/-- The transported defect uses the entire registered late projection, including the
inactive bins. -/
theorem response_registered_clock_full
    (head : O.Q = (RegisteredClockBlocks.ofClock (L.family H P) p o d).Q P.placement.map) :
    ∀ j v, PhysicalClockFactor.Q A j v = lateProjection d j v := by
  have h : O.Q = lateProjection d := L.fullLate H P p o d rfl head
  intro j v
  exact DFunLike.congr_fun (congrFun h j) v

/-- Price the initial cosine and completed sine terms on the registered
collision input just before inverse placement. -/
theorem response_registered_initial_clock_square
    (head : O.Q = (RegisteredClockBlocks.ofClock (L.family H P) p o d).Q P.placement.map)
    {G : QG.Canonical.ClockEntry.Bins} (bins : RegisteredClockBlocks.ActiveBins d G)
    (floor : 12 ≤ r d.s.floor) {q : ℝ} (hq : 0 ≤ q) :
    ∃ K ≥ (0 : ℝ), ∀ (v y : completedHilbert.E),
      let pre := (f).regular.symm ((f).particle.symm v)
      let u := (f).binding.symm ((f).placement.symm pre)
      Graph ((X).F.energy.power q) pre y →
      ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ q)^2 *
        (‖(f).occupied.symm (PhysicalClockFactor.cosine A j u)‖^2 +
          ‖((A).defect j).second (PhysicalClockFactor.sine A j u)‖^2) ≤ (K * ‖y‖)^2 :=
  response_initial_clock_square_before_placement A d
    (response_registered_clock_full L H P p o d head)
    (by norm_num) (response_registered_clock_cutPut_band d bins floor) hq

end QG.Scalar.Fields
