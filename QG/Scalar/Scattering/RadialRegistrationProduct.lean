import QG.Scalar.Scattering.RadialRegistrationUpper
import QG.Scalar.Scattering.UpperClock.Operators.PhysicalRadialComparison

/-! Reuse the exact six maps on the selected site placement. The weak
forms at the cut use the very same Fock waves, conserving measures and
collision operator as the construction before registration. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Witness Boson QG.Approximation Canonical

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X" => before c o.comparison
local notation "Y" => QG.Scalar.Integration.finalCut F plan o
variable {p : Packets (before c o.comparison)} {A : CollisionData} {ϑ : LogMass.Cutoff}
    {bands : ActiveBands.Data} {b : ℝ} {M : RadialDelay.UpperMesh}
    {d : RadialDelay.Design c M}

def lower (L : LowerClock.Data p A ϑ bands b) :
    LowerClock.Data (atCut F plan o p) A ϑ bands b :=
  ⟨L.offPoles,carrier F plan o L.total,L.shifts,flow F plan o L.shift,
    flow F plan o L.insert,L.displaced,L.lifted⟩

def pulse (Z : RadialPulse.Pulse A p ϑ d) :
    RadialPulse.Pulse A (atCut F plan o p) ϑ d :=
  ⟨carrier F plan o Z.total,flow F plan o Z.first,flow F plan o Z.second,
    Z.activeStar,Z.delayed⟩

/-- The unitaries can be chosen and tested before the placement and its
derivative floor are selected. -/
def factors : Factors X :=
  ⟨F.particle.map,F.radial.map,F.regular.map,F.placement.map,F.binding.map,
    F.clockRotation.map,F.occupied.map,F.emission.map,F.symmetries⟩

def product (R : RadialProduct.Data p A (factors F o)) :
    RadialProduct.Data (atCut F plan o p) A (QG.Scalar.Integration.registeredFactors F plan o) where
  M := R.M
  ϑ := R.ϑ
  massUnit := R.massUnit
  V := reserve F plan o R.V
  d := R.d
  windowsAboveThreshold := R.windowsAboveThreshold
  bands := R.bands
  low := lower F plan o R.low
  pulse := pulse F plan o R.pulse
  upper := upper F plan o R.upper
  lowOutside := R.lowOutside
  pulseBelow := R.pulseBelow
  pulseEnds := R.pulseEnds
  shiftEnds := R.shiftEnds
  swapEnds := R.swapEnds
  product := R.product

theorem product_graphs (R : RadialProduct.Data p A (factors F o)) (out : Bool)
    (h : R.EndGraphBounds out) : (product F plan o R).EndGraphBounds out := h

theorem coreBounds (h : FullCollisionCoreBounds p A) :
    FullCollisionCoreBounds (atCut F plan o p) A :=
  ⟨h.ratio_eq,h.mark_radius,h.integrable_ordinary,h.ordinary_bound⟩

/-- The wave implication now applies to the actual registered energy
map. The required identity of spectral coordinates is definitional. -/
theorem registered {L : LowerClock.Data p A ϑ canonicalActiveBands (c.mass * M.B)}
    {V : CellReserve.Data X M ϑ} {U : UpperClock.Data d V}
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true) (b : PhysicalRadialBounds L U)
    (hf : F.radial.map = RadialProduct.comparison L U) :
    let f := QG.Scalar.Integration.registeredFactors F plan o
    let q := atCut F plan o p
    (∃ R : RadialProduct.Data q A f, ∀ out, R.EndGraphBounds out) ∧
      RadialGroup.RadialEnds f ∧ DS.jointPowers (Y).F f.radial ∧ DS.jointPowers (Y).F f.radial.symm ∧
      (CellFrame.decaysOnFree Y (unitaryOp f.particle - 1) → CompleteWaves q f) := by
  let R := RadialProduct.assemble L U b.mass b.above b.outside b.shift
    (f := factors F o) hf
  obtain ⟨hR,he,_⟩ := b.register (factors F o) hf
  have hg := b.graphs
  dsimp only at hg
  rw [← hf] at hg
  refine ⟨⟨product F plan o R, fun out => product_graphs F plan o R out (hR out)⟩,
    he,hg.2.2.1,hg.2.2.2,?_⟩
  exact (coreBounds F plan o h).completeWaves_of_particle g rfl he

end QG.Scalar.Scattering.RadialRegistration
