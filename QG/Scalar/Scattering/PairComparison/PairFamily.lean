import QG.Scalar.Scattering.PairBook
import QG.Scalar.Scattering.PairComparison.PairPhysicalLists

/-! The outer maps needed by both prescriptions act on the completed
sector space before the independent site plans are chosen. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Witness Boson QG.Approximation Canonical Fields
open QG.Scalar.Integration.RegisteredSplitting (Choice)

variable {c : Constants}

/-- The placement is read in chronological order, with the inverse
clock rotation between the occupied and binding factors. -/
structure FieldTail (Q V B R O E : FactorMap (elementaryBoundary c)) : Prop where
  low : ∀ U ∈ [B.map,R.map,O.map,E.map],
    ∀ v, U ((elementaryBoundary c).boundary.fock.number.P (Set.Iic 2) v) =
      (elementaryBoundary c).boundary.fock.number.P (Set.Iic 2) v
  place : ∀ v, finiteCount (base c) 2 v → V.map v = v
  outer : ∀ v, finiteCount (base c) 1 v → Q.map v = v
  escape : FieldCutEscape (base c)
    ((((E.map.trans O.map).trans R.map.symm).trans B.map).trans V.map)
  free : CellFrame.decaysOnFree (base c) (unitaryOp (H := (base c).H) Q.map - 1)
  split : ∀ out, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (unitaryOp Q.map)

namespace PairSelection
variable {A : CollisionData} {τ : ℝ}
    (D : SmoothMixedCollision c A τ) (p : Packets (base c))

local notation "A₀" => adjusted A D.adjustment
local notation "σ₀" => pairComparisonData p A₀ D.ratio_eq
local notation "p₀" => pairComparisonPackets p A₀ D.ratio_eq

set_option maxHeartbeats 1600000 in
theorem register
    (S : PairSelection (x := before c σ₀) p₀ A)
    {a : ℝ} {T : ParticleCalibration.Table c}
    (K : ParticleCalibration.Calibration c S.design.windows S.fit.region.carrierStart a
      S.blocks.trialPower T)
    {N q j₀ : ℕ} {ε : ℝ} {C : WickVertexCubeFamily N}
    (Z : Choice c C q ε j₀ S.design.windows)
    (hZ : ∀ (F : FactorFamily (elementaryBoundary c)) {P : WeightedAxes} {m : ℕ → ℕ}
      (plan : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)
      (u : Packets (QG.Scalar.Integration.finalCut F plan o)), SingleTransport u Z.inner.map)
    (U : S.upper) (he : U.fit = S.fit)
    {Q V B R O E : FactorMap (elementaryBoundary c)} (h : FieldTail Q V B R O E)
    (m k : ℕ → ℕ) (o s : OperatingData completedHilbert) :
    let F := family K.particle (factor (σ := σ₀) (q := p₀) S U he) (Z.regular Q) V B R O E
    let plans := QG.Scalar.Integration.registeredPlans F m k
    QG.Scalar.Integration.RegisteredPair F plans.1 plans.2
      (pairOperating p A₀ D.ratio_eq o) (pairOperating p A₀ D.ratio_eq s) ∧
      BookPair c A₀ := by
  intro F plans
  let ops := pairOperating p A₀ D.ratio_eq o
  let stop := pairOperating p A₀ D.ratio_eq s
  exact bookPair D p o stop S K Z Q F plans.1 plans.2 U he rfl rfl rfl
    (hZ F plans.1 ops (atCut F plans.1 ops p₀)) h.low h.place h.outer h.escape h.free h.split

end PairSelection
end QG.Scalar.Scattering.RadialRegistration
