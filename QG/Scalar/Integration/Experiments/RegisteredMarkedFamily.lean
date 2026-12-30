import QG.Scalar.Integration.Experiments.RegisteredMarkedColumns
import QG.Scalar.Integration.Placement.RegisteredOpeningGraphs

/-! Bounds on the banks and the eight maps before either cut plan. The tuple price may be
larger than the localized table price. -/

noncomputable section
namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open Canonical.EmissionCovariance (Data)
open QG.Scalar.Binding.PrivateBinding (bind)
open RegisteredEmission (AllDepths PhysicalTuples)
open QG.Scalar.Binding.BindingCompletionGraph (OperatorGraphControl)
open QG.Scalar.Binding.PhysicalBindingShiftGraph (TwoSidedOrdinaryGraph)
open QG.Scalar.Microscopic.RadialEmissionBank (factorUnitary)
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n}
    {O : RegisteredReserveInputs (.marked T)} (L : Opening O)

/-- The microscopic estimates concern the primary operators before registration. The
occupied map and radial targets require no further graph assumptions. -/
structure Bounds (L : Opening O) : Prop where
  admitted : ∀ j, Data (x := (elementaryInputs c).witness) (L.read.column j)
  cosine : ∀ j, Data (x := (elementaryInputs c).witness)
    ((L.resolution j).bounded (fun t => (Real.cos (L.angle t) : ℂ)) * O.Q j)
  sine : ∀ j, Data (x := (elementaryInputs c).witness)
    ((L.resolution j).bounded (fun t => (Real.sin (L.angle t) : ℂ)) * O.Q j)
  head : OperatorGraphControl (elementaryInputs c).witness.F.energy L.bank.head
  headAdjoint : OperatorGraphControl (elementaryInputs c).witness.F.energy L.bank.head.adjoint
  source : TwoSidedOrdinaryGraph (x := (elementaryInputs c).witness) L.bank.source.shift

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- The physical level estimates give both head graphs and the two
source shifts. Covariance remains on the actual three columns. -/
theorem bounds {C₀ K : ℝ} (hK : 17 ≤ K) (h : AllDepths C₀ K n)
    (tuples : PhysicalTuples X C₀ n L.generators.generators)
    (admitted : ∀ j, Data (x := X) (L.read.column j))
    (cosine : ∀ j, Data (x := X)
      ((L.resolution j).bounded (fun t => (Real.cos (L.angle t) : ℂ)) * O.Q j))
    (sine : ∀ j, Data (x := X)
      ((L.resolution j).bounded (fun t => (Real.sin (L.angle t) : ℂ)) * O.Q j)) :
    L.Bounds := by
  obtain ⟨hV, hA, hS⟩ := registeredEmissionGraphs L.bank L.onDyad hK (h L.generators tuples)
  exact ⟨admitted, cosine, sine, hV, hA, hS⟩

variable (H : L.Bounds) (P : PrincipalFactors c)

def emission : FactorMap (elementaryBoundary c) :=
  let graph := QG.Scalar.Microscopic.RadialEmissionBank.factorUnitary_graph L.bank H.head H.headAdjoint H.source
  QG.Scalar.Microscopic.RadialEmissionBank.factorMap L.bank (elementaryBoundary c) rfl graph.1 graph.2

def rotation : FactorMap (elementaryBoundary c) :=
  QG.Scalar.Microscopic.PhysicalClockFactor.factorMapOfSourceBands (L.clock P) (elementaryBoundary c)
    (L.clockActions P H.admitted H.cosine H.sine) rfl O.low
    (mul_pos mass_pos O.band.lower_pos)
    (mul_le_mul_of_nonneg_left O.band.lower_le_upper mass_pos.le) O.band.fixes

/-- All eight maps are selected before either plan or operating table. -/
def family : FactorFamily (elementaryBoundary c) :=
  P.extend (bind T) (L.rotation H P) O.occupied (L.emission H)

theorem family_maps :
    let F := L.family H P
    F.spectral.map = P.maps.spectral ∧ F.stopped.map = (O.stopped P).finalMap ∧
      F.binding.map = (bind T).map ∧
      F.occupied.map = O.occupied.map ∧
      F.emission.map = factorUnitary L.bank ∧
      F.clockRotation.map = QG.Scalar.Microscopic.PhysicalClockFactor.unitary (L.clock P) :=
  ⟨rfl, (O.stopped_field P (L.rotation H P) (L.emission H)).1.symm,
    rfl, rfl, rfl, rfl⟩

/-- The binding shifts, occupied banks, exact high head and its clock blocks each fix the
original projection through degree two. -/
theorem cover : LowSectorIdentities (L.family H P) := by
  intro U hU v
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl
  · exact (QG.Scalar.Binding.PrivateBinding.low T v).1
  · exact (QG.Scalar.Microscopic.PhysicalClockFactor.fixes_lowNumber (L.clock P) O.low v).1
  · exact (O.occupied_low v).1
  · exact (QG.Scalar.Microscopic.RadialEmissionBank.factorUnitary_fixes_lowNumber L.bank
      (registeredAdmittedLow L.generators) v).1

/-- The registered installation uses these three equalities on the same fixed space, with
neither an extra head nor an additional schedule. -/
theorem fixed (v : completedHilbert.E) :
    let F := L.family H P
    F.occupied.map (T.fixed.fixed v) = T.fixed.fixed v ∧
    F.clockRotation.map (T.fixed.fixed v) = T.fixed.fixed v ∧
    F.emission.map (T.fixed.fixed v) = T.fixed.fixed v :=
  ⟨(O.occupied_fixed v).1, (L.clock_fixed P v).1, (L.emission_fixed v).1⟩

variable {axes : WeightedAxes} {m k : ℕ → ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m)
    (q : CutPlan (L.family H P).stopLaws axes k)
    (o s : OperatingData completedHilbert)

/-- Both plans can now be selected independently. The four late
actions transfer with the same whole unitaries to the registered cut. -/
theorem registration :
    let F := L.family H P
    let f := registeredFactors F p o
    let A := registeredPhysicalClock (L.clock P) F p o rfl
    RegisteredPair F p q o s ∧ Canonical.NewSupports f ∧
      f.occupied = O.occupied.map ∧
      f.emission = factorUnitary (registeredPhysicalEmission L.bank F p o) ∧
      f.clockRotation = QG.Scalar.Microscopic.PhysicalClockFactor.unitary A ∧
      A.defect = (L.clock P).defect ∧ A.resolution = L.resolution ∧ A.angle = L.angle :=
  ⟨registerPair _ p q o s, registeredSupports _ p o (L.cover H P), rfl,
    (registeredPhysicalEmission_unitary L.bank _ p o).symm,
    (registeredPhysicalClock_unitary (L.clock P) _ p o rfl).symm, rfl, rfl, rfl⟩

end QG.Scalar.Integration.Marked.Opening
