import QG.Scalar.Fields.Newton.Cubic.NewtonRegisteredOpening
import QG.Scalar.Fields.Newton.Cubic.NewtonTrialOpening
import QG.Scalar.Laboratory.NewtonRegistered

/-! One opening estimate for the weighing, moving kick and signed export price. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Witness Boson QG.Approximation Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {P : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)

local notation "w" => D.field F p o
local notation "e" => D.background F p o

/-- The opened physical graph and the seven low-energy tests give the
two calibration readings even before the reset price is supplied. -/
theorem newton_registered_low (kicks : NewtonKicks w e)
    (fit : NewtonTrialFits e D.S D.δ (NewtonLowEnergyFit w e completedSectors)) :
    MeasuredG w c.G ∧ Canonical.signedTensor w :=
  newton_calibration_of_limits w
    (fun _ _ _ _ h => newton_calibration_timing_of_flow w e h
      (newton_timing_limits_of_low_fit w e (lateShear c) completedSectors whiteBasis
        rfl D.linearizes D.entranceSize fit h))
    (fun b _ _ _ _ => newton_ray_energy_limit_of_kicks kicks (momentumPulse b))
    (fun b q f _ _ => newton_charge_of_kicks kicks b q f)

/-- Use the same actual pulse, fitted resolution and compact-segment
centres on the smaller chart for all Newton launches and all four paths.
In particular there is no independent fitted value on the reset stock. -/
theorem gateLimits_registered_trial
    (orders : QG.Scalar.Integration.RegisteredCutOrders (D.final F p o))
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    {pack : Packets (D.final F p o)} {A : CollisionData}
    {R : Canonical.RadialProduct.Data pack A (D.factors F p o)}
    (trial : NewtonTrialOpening R e (lateShear c) completedSectors)
    (upper : PathUpperCore (D.final F p o)) :
    NewtonKicks w e ∧
      ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ R : Reset l r c, Canonical.Gate.GateLimit w R := by
  have hf := newton_slab_assigned D F p o
  obtain ⟨hOpen, hPath⟩ := newton_registered_opening D F p o orders low
    (trial.prepared hf whiteBasis rfl)
  have kicks := D.kicks F p o hOpen
  obtain ⟨C, hC, form⟩ := upper.form
  exact ⟨kicks, gateLimits_of_openingGraph hf w e kicks completedSectors
    (lateShear c) whiteBasis rfl rfl hC form (orders.inverse (1/2) (by norm_num)) hPath⟩

end QG.Scalar.Laboratory
