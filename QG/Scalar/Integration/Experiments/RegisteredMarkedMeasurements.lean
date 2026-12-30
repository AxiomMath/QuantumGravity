import QG.Scalar.Integration.Splitting.RegisteredDyadicField
import QG.Scalar.Integration.Experiments.RegisteredFieldTail
import QG.Scalar.Integration.Experiments.RegisteredMarkedSelection
import QG.Scalar.Integration.Splitting.RegisteredOuterGraphs
import QG.Scalar.Scattering.RegisteredMeasurements

/-! Theorem 5's registered measurements on the marked opening. -/

noncomputable section

namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson Canonical QG.Approximation Fields
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration Scattering.RadialRegistration
open RegisteredEnergyOrigin (Probe Grants)
open RegisteredClockBlocks (ofClock)
open RegisteredEmission (PolygonCopies)
open RegisteredSplitting (FieldPair OuterBands)

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} {ρ : ℝ}
    (D : SmoothMixedCollision c A ρ)
    (S : Selection c (adjusted A D.adjustment))
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (he : U.fit = S.fit) (hfit : FittedFieldAction S.fit)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (L : Marked.Opening O) (H : L.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)

local notation "P" => calibratedPrincipal S cal (S.bounds U he) (Z.regular Q) V
local notation "F" => L.family H P
local notation "p" => Prod.fst (registeredPlans F m k)
local notation "q" => Prod.snd (registeredPlans F m k)
local notation "o" => RegisteredEnergyOrigin.operating S F ps G
local notation "X" => finalCut F p (o CalibrationFit.final)
local notation "f" => registeredFactors F p (o CalibrationFit.final)

include hfit in
/-- Use the marked table's field tail for both registered measurements and
retain its exact ordered columns for the remaining three tests. -/
theorem measured (h₀ : A.adjust = 0)
    {J : ℝ} (d : Canonical.BH.HighClock X f J) (enclosure : FieldPrincipalEnclosure d)
    (head : O.Q = (ofClock F p (o .final) d).Q V.map)
    {C₀ : ℝ} (copies : PolygonCopies L.generators C₀ N)
    (one : Function.Injective copies.s)
    (grid : ∀ key, let u := copies.s key
      u.2.2 ≤ 1/16 ∧ (∃ n : ℤ, u.2.1 = n * weight d.s u.1) ∧ ∃ m : ℕ, u.2.2 = m * d.s.ζ u.1)
    (frames : ∀ key, uniformFrames (copies.μ key))
    (poles : ∀ key, (copies.chart key).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole)
    {B price : ℝ} (hBand : OuterBands c B price Q.map)
    (free : Canonical.CellFrame.decaysOnFree (base c)
      (unitaryOp (H := (base c).H) Q.map - 1))
    (split : ∀ out, FieldPair (base c) out Q.map) :
    let packets := atCut F p (o .final) S.core.fullSignedPackets
    let w := Fields.field (F).finalLaws p (o .final)
    RegisteredPair F p q (o .final) (o .stopped) ∧
    Calibrated packets (adjusted A D.adjustment) f S.design.windows S.fit.region.carrierStart ∧
    CompleteWaves packets f ∧ PoleCorrelation w ∧ BookPair c (adjusted A D.adjustment) ∧
    ∃ (z : Residues packets f w) (M : Ends z) (T : Op (X).H),
      z.D = markOperator w ∧
      z.vacuum = (fun j g => (X).J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
      OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M ∧
      AnnularFieldLimits M ∧ FieldWaves M ∧ FastFiveDirect M ∧
      (MarkedDatedFive M → Canonical.FiveLegs M ∧ BothProbabilities M ∧
        ((∀ d ≥ 4, ∃ b bound : ℝ, 0 < bound ∧ UniformDatedEnergyPairings M d b bound) →
          SoftColumns M → Canonical.Scattering w f ∧ RadialAssignment.Selected w f ∧
            ScatteringWith true w f)) := by
  have tail := L.fieldTail H P p (o .final) d enclosure head copies one grid frames poles
    Q hBand.particle free (fun out => (split out).1)
  exact S.registeredMeasurements D h₀ cal he hfit Z tail m k (o .final) (o .stopped)

end QG.Scalar.Integration.Marked.Opening
