import QG.ScalarModel.WickField

/-! Volume I · A prescription with an actual solution and the specialized fits. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

variable {c : Constants}

section Data
variable {H : Hilbert}

def unitaryOp (U : Unitary H H) : Op H := U.toLinearIsometry.toContinuousLinearMap

def pullOp (U : Unitary H H) (B : Op H) : Op H :=
  unitaryOp U.symm * B * unitaryOp U

/-- A chart overlap on the reduced Cauchy data. The directional derivatives
are taken in the full Schwartz topology. -/
structure SectionChange where
  source : Set Label
  target : Set Label
  chart : Label ≃ Label
  maps : Set.BijOn chart source target
  tangent : Label → (Label ≃L[ℝ] Label)
  variation : ∀ z ∈ source, ∀ w, Tendsto
    (fun t : ℝ => t⁻¹ • (chart (z + t • w) - chart z)) (𝓝[≠] 0) (𝓝 (tangent z w))
  symplectic : ∀ z ∈ source, ∀ u v, sigma (tangent z u) (tangent z v) = sigma u v

structure ClassicalData (c : Constants) where
  localChart : Chart c
  transitions : Set SectionChange

structure RegulatedTests where
  modes : Modes
  shape : ShapeFlow

structure Identification (H : Hilbert) where
  field : Unitary H H
  spectral : Unitary H H

structure BoundaryData (c : Constants) (H : Hilbert) where
  fock : Fock H c.hbar
  cut : CutField c H fock
  symmetry : Symmetries fock

/-- The free evolution is that of the named Fock coordinates. Channel phases,
pole factors, and the collision generator need not be field coordinates. -/
structure Comparison (H : Hilbert) where
  inject : Bool → Iso H H
  phaseShift : Bool → ℝ → Unitary H H
  polarizations : Space3 → Axis → Space3
  normalization : Space3 → ℝ
  resolution : ℕ → ℝ
  generator : Spectrum H

/-- An ordered calibration can use previous records when specifying the next
reading. The admissible intervals and the selected real measurements are separate. -/
structure CalibrationRow (H : Hilbert) where
  stock : List ℝ → Density H.E
  observe : List ℝ → Op H
  real : ∀ l, IsSelfAdjoint (observe l)
  target : List ℝ → ℝ
  tolerance : ℝ
  nonnegative : 0 ≤ tolerance

def Fits : List (CalibrationRow H) → List ℝ → List ℝ → Prop
  | [], _, y => y = []
  | row :: rows, r, y => ∃ v tail, y = v :: tail ∧ v = ((row.stock r).read (row.observe r)).re ∧
      |v - row.target r| ≤ row.tolerance ∧ Fits rows (r ++ [v]) tail

/-- A request specifies a proposed instrument including its records and all
resources it will use. A permission can depend on the entire prior record.
Concrete experiment predicates below constrain the proposal and its prices. -/
structure Request (H : Hilbert) where
  port : Hilbert
  outcome : Type
  [events : MeasurableSpace outcome]
  [borel : StandardBorelSpace outcome]
  background : Label
  stock : Density H.E
  history : ℕ × (ℕ → ℝ)
  clock : Spectrum port
  controls : List (ℝ → Op H)
  peak : ℝ
  work : ℝ
  proposed : Instrument H port (ℕ × (ℕ → ℝ)) outcome

attribute [instance] Request.events Request.borel

/-- The eight entries C, N, L, J, B, S_cmp, K_fit, I of def:realized.
The carrier is shared with the solution by a dependent index. -/
structure Prescription (c : Constants) (H : Hilbert) where
  classical : ClassicalData c
  tests : RegulatedTests
  finiteLaw : Series
  identify : Identification H
  boundary : BoundaryData c H
  comparison : Comparison H
  calibrate : List (CalibrationRow H)
  available : Request H → Bool

structure Solution (C : Continuum c.hbar) (θ : Prescription c C.H) where
  cutoff : Regulator c
  reductions : cutoff.chart = θ.classical.localChart
  lists : cutoff.original = θ.tests.modes
  changes : cutoff.flow = θ.tests.shape
  coefficients : cutoff.series = θ.finiteLaw
  embed : Placement cutoff C
  vacuum : C.D.S.vacuum = θ.boundary.fock.o
  fields : ∀ z v, C.D.S.act (.disp z) v =
    θ.identify.field (θ.boundary.cut.W z (θ.identify.field.symm v))
  charges : Transported C.charge θ.boundary.fock.charge θ.identify.spectral
  boosts : Lorentz → Unitary C.H C.H
  action : ∀ A v, boosts A v = θ.identify.spectral.symm
    (θ.boundary.fock.boost A (θ.identify.spectral v))
  comparison : Bool → Iso C.H C.H
  injections : comparison = θ.comparison.inject
  readings : List ℝ
  selected : Fits θ.calibrate [] readings
  operation : ∀ r : Request C.H, Option (Instrument C.H r.port (ℕ × (ℕ → ℝ)) r.outcome)
  implements : ∀ r, operation r = if θ.available r then some r.proposed else none

structure Realized (c : Constants) where
  C : Continuum c.hbar
  θ : Prescription c C.H
  Q : Solution C θ

end Data

abbrev Realized.H (x : Realized c) := x.C.H
abbrev Realized.F (x : Realized c) := x.θ.boundary.fock
abbrev Realized.J (x : Realized c) := x.θ.identify.field
abbrev Realized.energyMap (x : Realized c) := x.θ.identify.spectral
abbrev Realized.D (x : Realized c) := x.C.D
abbrev Realized.o (x : Realized c) := x.C.D.S.vacuum

def Realized.wait (x : Realized c) (t : ℝ) := x.D.S.act (.wait t)
def Realized.kick (x : Realized c) (z : Label) := x.D.S.act (.disp z)
def Realized.cutWait (x : Realized c) (t : ℝ) := pullOp x.J (unitaryOp (x.wait t))

def IdentityInjections (x : Realized c) : Prop :=
  (∀ s v, x.Q.comparison s v = v) ∧ (∀ s t v, x.θ.comparison.phaseShift s t v = v)

def ElementaryPoint (x : Realized c) : Prop :=
  (∀ v, x.J v = v) ∧ (∀ v, x.energyMap v = v) ∧ IdentityInjections x ∧
  (∀ r, x.θ.available r = true) ∧ Inequivalent x.θ.boundary.cut

/-- Theorem 2. The cutoff law is part of x, even for the identity maps. -/
def Elementary : Prop :=
  ∀ c : Constants, ∃ x : Realized c,
    ElementaryPoint x ∧ FullFit x.Q.cutoff x.C x.Q.embed

/-- The factors are entire equivariant unitaries, including their defects.
The stopped and final maps use the same initial factors. -/
structure Factors (x : Realized c) where
  particle : Unitary x.H x.H
  radial : Unitary x.H x.H
  regular : Unitary x.H x.H
  placement : Unitary x.H x.H
  binding : Unitary x.H x.H
  clockRotation : Unitary x.H x.H
  occupied : Unitary x.H x.H
  emission : Unitary x.H x.H
  symmetries : ∀ U ∈ [particle, radial, regular, placement, binding, clockRotation, occupied,
    emission], x.θ.boundary.symmetry.equivariant U

variable {x : Realized c}

def Factors.stopped (f : Factors x) : Unitary x.H x.H :=
  (((f.occupied.trans f.binding).trans f.placement).trans f.regular).trans f.particle

def Factors.finalMap (f : Factors x) : Unitary x.H x.H :=
  (((((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).trans
    f.placement).trans f.regular).trans f.particle

def Assigned (x : Realized c) (f : Factors x) : Prop :=
  x.energyMap = f.particle.symm.trans f.radial ∧ x.J = f.finalMap ∧
    IdentityInjections x ∧ GraphControl x.F.energy (x.J.trans x.energyMap) ∧
    GraphControl x.F.energy (x.J.trans x.energyMap).symm

def StoppedComparison (x y : Realized c) (f : Factors x) (U : Unitary y.H x.H) : Prop :=
  (∀ v, U (y.J v) = f.stopped (U v)) ∧
  (∀ v, U (y.energyMap v) = x.energyMap (U v)) ∧
  (∀ z v, U (y.θ.boundary.cut.W z v) = x.θ.boundary.cut.W z (U v)) ∧
  FullFit y.Q.cutoff y.C y.Q.embed

/-- 16(i) imports the oscillator conclusions with the *final* maps. -/
def ScalarContinuum (x : Realized c) : Prop :=
  FullFit x.Q.cutoff x.C x.Q.embed ∧
    ∀ bg bs, Tests (x.Q.cutoff.array bg bs actualLevel) x.C.kernel x.C.extended

theorem elementaryHasLimit (h : Elementary) (c : Constants) (bg bs : ℕ) :
    ∃ x : Realized c, ElementaryPoint x ∧ HasLimit (x.Q.cutoff.array bg bs actualLevel) := by
  obtain ⟨x, hx, fit⟩ := h c
  exact ⟨x, hx, x.C, _, (fit.finite bg bs).2.1⟩

theorem assignedKick (x : Realized c) (f : Factors x) (h : Assigned x f) (z : Label) (v : x.H.E) :
    x.kick z v = f.finalMap (x.θ.boundary.cut.W z (f.finalMap.symm v)) := by
  change x.D.S.act (.disp z) v = _
  rw [x.Q.fields]
  exact congrArg (fun U : Unitary x.H x.H => U (x.θ.boundary.cut.W z (U.symm v))) h.2.1

end QG.ScalarModel
