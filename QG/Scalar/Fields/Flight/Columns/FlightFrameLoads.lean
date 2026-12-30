import QG.Scalar.Fields.Flight.Columns.FlightFrameJetRead
import QG.Scalar.Fields.Flight.Columns.FlightFrameGauge
import QG.Scalar.Fields.Flight.Screen.FlightFramePhysicalRecovery

/-! The spatial errors of a shared trial auxiliary in the two
Hamilton equations. All loads are on the actual, uncut background.
A Schwartz flux may be integrated by parts in each equation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped SchwartzMap

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Flux" => 𝓢(Space3, ℝ)
local notation "Gauge" => (Flux) × (Axis → Flux) × (Axis → Axis → Flux)

/-- The trial auxiliary equations in value and gradient coordinates.
The value error is tested against a homogeneous Sobolev function. -/
def FlightFrameAuxLoad (T : Space3 → (Jet) →L[ℝ] ℝ) (L : ℝ) : Prop :=
  ∃ (D : AuxiliarySlot → Axis → Flux) (f g : Function3),
    MemLp f (6/5) volume ∧ lpNorm f (6/5) volume ≤ L ∧
    MemLp g 2 volume ∧ lpNorm g 2 volume ≤ L ∧
    ∀ᵐ x ∂volume, ∀ i : AuxiliarySlot,
      let A := (T x).comp flightFrameAuxJet
      ‖A (Pi.single (.inl i) 1) - ∑ k, partialD (D i k) k x‖ ≤ ‖f x‖ ∧
      ∀ k, ‖A (Pi.single (.inr (i,k)) 1) - D i k x‖ ≤ ‖g x‖

/-- The free errors in the two symplectic slots modulo the
annihilator of the TT projection. The test includes the scalar. -/
def FlightFrameFreeLoad (c : Constants) (T : Space3 → (Jet) →L[ℝ] ℝ) (W : Amp) (L : ℝ) : Prop :=
  ∃ (D : Component → Axis → Flux) (u v : Gauge) (g : Function3),
    MemLp g 2 volume ∧ lpNorm g 2 volume ≤ L ∧
    ∀ᵐ x ∂volume, ∀ i : Component,
      let A := (T x).comp (flightFrameFreeJet c)
      ‖A (Pi.single i 1,0,0) + velocity W i x - (∑ k, partialD (D i k) k x) -
        flightFrameGauge u.1 u.2.1 u.2.2 i x‖ ≤ ‖g x‖ ∧
      ‖A (0,Pi.single i 1,0) - position W i x -
        flightFrameGauge v.1 v.2.1 v.2.2 i x‖ ≤ ‖g x‖ ∧
      ∀ k, ‖A (0,0,Pi.single k (Pi.single i 1)) - D i k x‖ ≤ ‖g x‖

/-- One strong auxiliary is used in the differentiated constraints
and in the free generator, before the graph is eliminated. -/
def FlightFrameResidual (c : Constants) (y : Amp) (p : Aux) (v W : Amp) (L : ℝ) : Prop :=
  ∃ a : Auxiliary 2,
    let T := fun x => fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (flightFrameBase c y p x)
      (flightFrameVariation c v (realizeAux a) x)
    FlightFrameAuxLoad T L ∧ FlightFrameFreeLoad c T W L

end QG.Scalar.Fields
