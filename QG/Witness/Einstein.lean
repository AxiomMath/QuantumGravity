import QG.Approximation.Regulators.Supplies
import QG.Approximation.Symbols.Common
import QG.Geometry.Constraints.EinsteinChart
import QG.Geometry.Hamiltonian.SolvedPlanes
import QG.Witness.Relative

/-! The solved Einstein chart is fixed before the choice of modes,
series and walls. At each placement use the very same finite blocks
for the entire operator, all-site phase and the count tests. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Witness
open ScalarModel Construction QG.Approximation Boson

def einsteinPlan (c : Constants) (P : WeightedAxes) (s : Series) : Plan c :=
  P.plan (Geometry.einsteinChart c) s fun a =>
    Geometry.plane_bounds _ (Geometry.liftLinear (P.basis a))

structure ChosenBlocks (c : Constants) where
  axes : WeightedAxes
  series : Series
  degrees : Degrees
  ref : References (einsteinPlan c axes series)
  padded : PaddedStages (einsteinPlan c axes series) degrees ref
  wall : WallFits degrees ref series.wall
  prices : BlockPrices (einsteinPlan c axes series) degrees
  bounds : Cutoffs.FiniteBlocks (padded.visits wall) (padded.visits wall).values

variable {c : Constants}

namespace ChosenBlocks
variable (b : ChosenBlocks c)

abbrev plan := einsteinPlan c b.axes b.series

theorem planes (a : Site) :
    Geometry.PlaneBounds b.plan.chart (Geometry.liftLinear (b.plan.basis a)) :=
  Geometry.plane_bounds _ _

def data : Cutoffs.FiniteData b.plan :=
  b.padded.finiteData b.wall b.planes b.prices b.bounds

def Bottom (a : Site) (l : Level) : Prop :=
  let A := b.data.regulator.law a l
  let v := refVector b.ref a
  A.bottom ∈ Set.Icc (b.ref a).κ (b.ref a).limit ∧ A.dyn.simple ∧
    7 / 8 ≤ ‖Cutoffs.groundProjection A.dyn v‖ ^ 2 ∧
    0 < (⟪v,A.dyn.S.vacuum⟫_ℂ).re ∧
    ∀ u y, Graph A.dyn.energy.operator u y → ⟪u,A.dyn.S.vacuum⟫_ℂ = 0 →
      (7 * (b.ref a).Δ / 8) * ‖u‖ ^ 2 ≤ (⟪u,y⟫_ℂ).re

theorem finite (a : Site) (j : ℕ) (ha : InBox j a) (d : ℕ) (hd : Even d)
    (hi : b.degrees.J (max (counts a).index j) ≤ d) (w : Wall) :
    b.Bottom a (some (d,w)) := by
  have he : b.data.regulator.law a (some (d,w)) =
      Oscillator.atDegree b.plan (refVector b.ref) a d hd w :=
    Oscillator.siteLaw_even b.plan (refVector b.ref) _ a d hd w
  rw [Bottom,he]
  exact b.padded.finite_ground b.wall a j ha d hd hi w

theorem entire (a : Site) : b.Bottom a none :=
  b.padded.infinite_ground b.wall b.planes b.prices b.bounds a

theorem limits (a : Site) : SiteLimits b.data.regulator a :=
  let h := b.data.site a
  ⟨h.2.1, fixedGround a h.2.1, h.1, b.data.normResolvent a, b.data.normProjection a⟩

/-- Test only the actual untruncated finite products, against the
specified continuum family. The placement is independent of the
degree, strength and two box radii. -/
def Matches (C : Continuum c.hbar) (Z : Cutoffs.Values C.H) : Prop :=
  ∃ U : Placement b.data.regulator C,
    Nonempty (Cutoffs.StageTests b.data.regulator C U b.data.visits.values Z)

theorem free (h : b.Matches (Boson.continuum c) (Boson.values c)) :
    ∃ I : FreeStages c, I.columns.data.regulator = b.data.regulator := by
  obtain ⟨U,⟨T⟩⟩ := h
  exact ⟨FreeStages.ofTests b.data U T,rfl⟩

theorem prescribed {m : Identification completedHilbert}
    (h : MapLaws (elementaryBoundary c) m)
    (ht : b.Matches (h.onCut.continuum (Boson.cutPowerCore c)) (prescribedActions h.onCut).values) :
    ∃ I : CutStages c (m.field.trans m.spectral), I.columns.data.regulator = b.data.regulator := by
  obtain ⟨U,⟨T⟩⟩ := ht
  exact ⟨h.stagesOfTests b.data U T,rfl⟩

end ChosenBlocks

theorem finiteOfBlocks (supply : ∀ c, ∃ b : ChosenBlocks c,
    b.Matches (Boson.continuum c) (Boson.values c)) : FiniteSupply := by
  intro c
  obtain ⟨b,h⟩ := supply c
  exact ⟨b.plan,b.data,h⟩

end QG.Witness
