import QG.Scalar.Scattering.PairComparison.PairEvolution

/-! Install the auxiliary Stone spectrum at the comparison slot of the
separately registered auxiliary continuum. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- The actual signed auxiliary spectrum furnished by its physical group. -/
def pairSpectrum (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio) : Spectrum x.H :=
  (exists_pairSpectrum p A hA).choose

theorem pairSpectrum_stone (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio) :
    Stone (pairSpectrum p A hA) (pairEvolution p A hA) :=
  (exists_pairSpectrum p A hA).choose_spec.1

theorem pairSpectrum_operator (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio) :
    (pairSpectrum p A hA).operator = (pairLiftCoreOperator p A hA).closure :=
  (exists_pairSpectrum p A hA).choose_spec.2

/-- Preserve the polarization, normalization and resolution conventions
of the registered comparison, and choose identity injections and phases. -/
def pairComparisonData (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio) : Comparison x.H :=
  { x.θ.comparison with
    inject := fun _ => (LinearIsometryEquiv.refl ℂ x.H.E).toLinearIsometry
    phaseShift := fun _ _ => LinearIsometryEquiv.refl ℂ x.H.E
    generator := pairSpectrum p A hA }

private def realizationComparison (x : Realized c) (S : Comparison x.H) : Realized c :=
  ⟨x.C, { x.θ with comparison := S }, {
    cutoff := x.Q.cutoff
    reductions := x.Q.reductions
    lists := x.Q.lists
    changes := x.Q.changes
    coefficients := x.Q.coefficients
    embed := x.Q.embed
    vacuum := x.Q.vacuum
    fields := x.Q.fields
    charges := x.Q.charges
    boosts := x.Q.boosts
    action := x.Q.action
    comparison := S.inject
    injections := rfl
    readings := x.Q.readings
    selected := x.Q.selected
    operation := x.Q.operation
    implements := x.Q.implements }⟩

/-- Equip the auxiliary registered continuum with its own comparison time
evolution without moving its field, fit or operations. -/
def pairComparisonRealization (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio) :
    Realized c := realizationComparison x (pairComparisonData p A hA)

theorem pairComparisonRealization_identity (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) : IdentityInjections (pairComparisonRealization p A hA) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem pairComparisonRealization_fit (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (hfit : FullFit x.Q.cutoff x.C x.Q.embed) :
    let y := pairComparisonRealization p A hA
    FullFit y.Q.cutoff y.C y.Q.embed :=
  hfit

/-- The canonical packets and the conserving measures are identical on
measurable momentum labels for the same auxiliary Fock representation. -/
def pairComparisonPackets (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio) :
    Packets (pairComparisonRealization p A hA) :=
  ⟨p.inject, p.same, p.others, p.measure, p.coarea⟩

theorem pairComparisonRealization_generator (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) : GeneratorLaw (pairComparisonPackets p A hA) A false := by
  apply pairGeneratorLaw_of_operator_eq _ A hA
  exact pairSpectrum_operator p A hA

theorem pairComparisonRealization_evolution (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (t : ℝ) (v : x.H.E) :
    collision (pairComparisonRealization p A hA) t v = pairEvolution p A hA t v :=
  ((pairSpectrum_stone p A hA).1 t v).symm

end QG.Scalar.Scattering
