import QG.Scalar.Scattering.Radial.RadialMotionProduct
import QG.Scalar.Scattering.RadialRegistrationProduct

/-! The fitted radial comparison is an actual factor on the elementary
boundary. Its physical sign, charges, vacuum and graphs precede the
choice of either registered plan. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Witness Boson QG.Approximation Canonical
open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison

variable {c : Constants} {A : CollisionData} {p₀ : Packets (base c)}
    (h : FullCollisionCoreBounds p₀ A)
    {M : RadialDelay.UpperMesh} {d : RadialDelay.Design c M} {ϑ : LogMass.Cutoff}
    {C : CellReserve.Blocks M} {hres : 1 ≤ C.Eres}

variable {L : LowerClock.Data h.fullSignedPackets A ϑ canonicalActiveBands (c.mass * M.B)}
    {U : UpperClock.Data d (physicalReserveData h.fullSignedRealization C ϑ hres)}

def operating (o : OperatingData completedHilbert) : OperatingData completedHilbert :=
  { o with
    comparison := h.fullSignedComparisonData
    inject := fun _ _ => rfl
    phase := fun _ _ _ => rfl }

def factor (b : PhysicalRadialBounds L U) : FactorMap (elementaryBoundary c) where
  map := RadialProduct.comparison L U
  symmetry := b.equivariant h.fullSignedRealization_generator (installedBounds h)
  forward := b.graphs.1
  backward := b.graphs.2.1

/-- Retain the original signed lift, the physical generator on its whole
core, the selected radial product, and the two wave comparisons on
the final site placement. -/
structure Installed {x : Realized c} (q : Packets x) (A : CollisionData) (f : Factors x) : Prop where
  injections : IdentityInjections x
  generator : GeneratorLaw q A true
  ceilings : Ceilings q A
  separation : WindowSeparation A c
  deflection : DeflectionLaw q A
  core : FullCollisionCoreBounds q A
  radial : ∃ R : RadialProduct.Data q A f, ∀ out, R.EndGraphBounds out
  ends : RadialGroup.RadialEnds f
  powers : DS.jointPowers x.F f.radial
  inverse : DS.jointPowers x.F f.radial.symm
  waves : CellFrame.decaysOnFree x (unitaryOp f.particle - 1) → CompleteWaves q f

theorem install (b : PhysicalRadialBounds L U)
    (hC : Ceilings h.fullSignedPackets A) (hs : WindowSeparation A c)
    (hd : DeflectionLaw h.fullSignedPackets A)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = factor h b)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) :
    let ops := operating h o
    Installed (atCut F plan ops h.fullSignedPackets) A (QG.Scalar.Integration.registeredFactors F plan ops) := by
  let ops := operating h o
  have hf : F.radial.map = RadialProduct.comparison L U :=
    congrArg FactorMap.map hF
  obtain ⟨hR,he,hP,hI,hW⟩ := registered F plan ops (p := h.fullSignedPackets)
    (installedBounds h) h.fullSignedRealization_generator b hf
  exact ⟨⟨ops.inject,ops.phase⟩, h.fullSignedRealization_generator,hC,hs,hd,
    coreBounds F plan ops (installedBounds h),hR,he,hP,hI,hW⟩

end QG.Scalar.Scattering.RadialRegistration
