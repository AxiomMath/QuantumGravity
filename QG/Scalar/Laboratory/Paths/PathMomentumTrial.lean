import QG.Scalar.Laboratory.NewtonMomentumPlaced
import QG.Scalar.Laboratory.NewtonRestFlight
import QG.Scalar.Laboratory.Paths.PathMomentumNewton

/-! Calibration and every paid reset from the same temporal trial resolution. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Fields Witness QG.Approximation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {P : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)

local notation "w" => D.field F p o
local notation "e" => D.background F p o

section Energy

variable
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (upper : PathUpperCore (D.final F p o))
    (inverse : PathFirstInverse (D.final F p o))
    {pack : Packets (D.final F p o)} {A : CollisionData}
    (R : Canonical.RadialProduct.Data pack A (D.factors F p o))

include low upper inverse

/-- Both the actual perturbed wait price and the low-energy escape test
use the first graph of this same physical inverse. -/
theorem gateLimits_registered_value (value : MomentumValue w completedSectors) :
    (∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ B : Reset l r c, Canonical.Gate.GateLimit w B) ∧
    (NewtonTrialFits e D.S D.δ (fun z _ =>
      NewtonTrialExit R e (lateShear c) completedSectors whiteBasis z) →
        Canonical.Entanglement w c.G) := by
  have hf := newton_slab_assigned D F p o
  have hp := D.centres F p o le_rfl
  obtain ⟨C, hC, form⟩ := upper.form
  have gates := gateLimits_of_controlledValue_first hf w completedSectors (lateShear c) whiteBasis
    rfl rfl hC form inverse value.paths
  refine ⟨gates, fun wait => ?_⟩
  have fit := newton_low_fit_of_trial_exit_first R hf w e (lateShear c) completedSectors
    whiteBasis rfl inverse hp low wait
  have cal := newton_calibration_of_low_fit w e (lateShear c) completedSectors whiteBasis
    rfl D.linearizes D.entranceSize fit hf hC form (value.mean hf (lateShear c) whiteBasis rfl)
  exact entanglement_of_gateLimits cal gates

/-- The only high order is for the regular and radial pair. The five
maps preceding it use their actual coarse graph controls. -/
theorem gateLimits_registered_placed
    (after : QG.Scalar.Integration.PowerOrderOn (elementaryBoundary c).boundary.fock.energy
      (F.regular.map.trans F.radial.map) Set.univ 16 16)
    (trial : NewtonMomentumTrial R (lateShear c) completedSectors whiteBasis) :
    (∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ B : Reset l r c, Canonical.Gate.GateLimit w B) ∧
    (NewtonTrialFits e D.S D.δ (fun z _ =>
      NewtonTrialExit R e (lateShear c) completedSectors whiteBasis z) →
        Canonical.Entanglement w c.G) := by
  let P₀ := (((F.emission.trans F.occupied).trans F.clockRotation.inverse).trans F.binding).trans
    F.placement
  have value := trial.value_placed (newton_slab_assigned D F p o) w e rfl
    (D.centres F p o le_rfl) low P₀.forward after
  exact gateLimits_registered_value D F p o low upper inverse R value

end Energy

/-- The nearby scalar columns alone suffice for all paid gates. The
seven waits use the very same radial product, background and field. -/
theorem gateLimits_registered_momentum
    (orders : QG.Scalar.Integration.RegisteredCutOrders (D.final F p o))
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (upper : PathUpperCore (D.final F p o))
    {pack : Packets (D.final F p o)} {A : CollisionData}
    {R : Canonical.RadialProduct.Data pack A (D.factors F p o)}
    (trial : NewtonMomentumTrial R (lateShear c) completedSectors whiteBasis) :
    (∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ B : Reset l r c, Canonical.Gate.GateLimit w B) ∧
    (NewtonTrialFits e D.S D.δ (fun z _ =>
      NewtonTrialExit R e (lateShear c) completedSectors whiteBasis z) →
        Canonical.Entanglement w c.G) := by
  have value := trial.value (newton_slab_assigned D F p o) orders w e rfl
    (D.centres F p o le_rfl) low
  have inverse : PathInverse (D.final F p o) := orders.inverse (1/2) (by norm_num)
  exact gateLimits_registered_value D F p o low upper inverse.first R value

end QG.Scalar.Laboratory
