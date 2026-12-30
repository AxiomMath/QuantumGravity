import QG.Scalar.Scattering.RadialRegistration

/-! Register the upper clock on the same free data and collision graph.
All operator and vector fields are copied from the chosen clock. -/

noncomputable section

namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Witness Boson QG.Approximation Canonical

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X" => before c o.comparison
local notation "Y" => QG.Scalar.Integration.finalCut F plan o

variable {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff}

private def lane {j n : ℕ} {p : CellReserve.Profile c M ϑ j}
    {shapes : Space3 → Set (Shell n)} (L : CellReserve.Lane X p shapes) :
    CellReserve.Lane Y p shapes :=
  ⟨L.range,L.closed,L.exactRange,L.inCell,L.realRange,L.ample⟩

/-- Keep both reserve lanes on the original profiles and subspaces. -/
def reserve (V : CellReserve.Data X M ϑ) : CellReserve.Data Y M ϑ where
  blocks := V.blocks
  four j hj :=
    let A := V.four j hj
    ⟨A.profile,lane F plan o A.lane⟩
  fourWidth := V.fourWidth
  large j k hj hk :=
    let A := V.large j k hj hk
    ⟨A.profile,A.width,A.shapes,A.patch,A.geometry,lane F plan o A.lane⟩

private def injection {massFloor high : ℝ}
    (I : CellFrame.Injection X massFloor high) : CellFrame.Injection Y massFloor high where
  profile := I.profile
  starts := I.starts
  chart := I.chart
  chartNorm := I.chartNorm
  chartRange := I.chartRange
  chartCharge := I.chartCharge
  chartBoost := I.chartBoost
  chartParity := I.chartParity
  chartReversal := I.chartReversal
  map := I.map
  metric := I.metric
  three := I.three
  charge := I.charge
  equivariant := I.equivariant
  weightBorel := I.weightBorel
  weighted := I.weighted

private def reference {massFloor high : ℝ}
    (R : CellFrame.Reference X M massFloor high) : CellFrame.Reference Y M massFloor high where
  profile := R.profile
  smooth := R.smooth
  compact := R.compact
  nonneg := R.nonneg
  annulus := R.annulus
  annular := R.annular
  angleMargin := R.angleMargin
  angle := R.angle
  support := R.support
  exchange := R.exchange
  reversed := R.reversed
  rotations := R.rotations
  normalized := R.normalized
  vec := R.vec
  occupied := R.occupied
  wave := R.wave
  aperture := R.aperture
  aperture_pos := R.aperture_pos
  contrast := R.contrast

private def frame {Q : Op ((X).H)} (A : CellFrame.Data X M Q) : CellFrame.Data Y M Q where
  massFloor := A.massFloor
  high := A.high
  massAboveThreshold := A.massAboveThreshold
  highAboveThreshold := A.highAboveThreshold
  injection := injection F plan o A.injection
  reference := reference F plan o A.reference
  Qa := A.Qa
  Pa := A.Pa
  Pb := A.Pb
  swap := A.swap
  sourceProjection := A.sourceProjection
  activeProjection := A.activeProjection
  pairProjection := A.pairProjection
  subprojection := A.subprojection
  sourceMass := A.sourceMass
  sourceHigh := A.sourceHigh
  sourceCount := A.sourceCount
  sourceEquivariant := A.sourceEquivariant
  activeRange := A.activeRange
  activeCount := A.activeCount
  pairCount := A.pairCount
  pairAboveThreshold := A.pairAboveThreshold
  pairEquivariant := A.pairEquivariant
  pairContains := A.pairContains
  sourceFrame := A.sourceFrame
  activeFrame := A.activeFrame
  sourceFibres := A.sourceFibres
  activeFibres := A.activeFibres
  pairFibres := A.pairFibres
  orthogonal := A.orthogonal
  orthogonalPair := A.orthogonalPair
  cells := A.cells
  exchange := A.exchange
  symmetric := A.symmetric
  sourceDecay := A.sourceDecay
  activeDecay := A.activeDecay
  pairDecay := A.pairDecay

private def region {W : RadialDelay.Windows} {a : ℝ} {n : ℕ}
    (A : CellRegion.Data X W a n) : CellRegion.Data Y W a n :=
  ⟨A.a_pos,A.profiles,A.stage_min,A.carrierStart,A.carrierStart_pos,A.measurable,
    A.active,A.projection,A.wave⟩

variable {d : RadialDelay.Design c M}

private def fit {V : CellReserve.Data X M ϑ} (A : UpperClock.Fit (x := X) d V) :
    UpperClock.Fit (x := Y) d (reserve F plan o V) := by
  exact ⟨region F plan o A.region,A.X,A.projection,A.union,A.excludes,A.reserve,A.flat,
    A.spatial,A.outside,A.reduces,A.map,A.realMap,A.support,A.matching,A.ends⟩

/-- Register the same upper fit, frame, radial carrier, and insertion flow. -/
def upper {V : CellReserve.Data X M ϑ} (U : UpperClock.Data (x := X) d V) :
    UpperClock.Data (x := Y) d (reserve F plan o V) := by
  exact ⟨fit F plan o U.fit,frame F plan o U.frame,carrier F plan o U.total,U.delay,
    flow F plan o U.insert,U.compression,U.fixed,U.cells,U.below⟩

end QG.Scalar.Scattering.RadialRegistration
