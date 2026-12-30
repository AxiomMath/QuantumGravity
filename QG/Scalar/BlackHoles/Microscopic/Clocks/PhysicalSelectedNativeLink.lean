import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedSource
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalNativeEnergyLink

/-! Use the native energy-stable terminal link on the same feed as the
timed mixer selection, body placement and dated exit. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (Link Live)

namespace QG.Scalar.Microscopic.PhysicalSelectedNativeLink

open PhysicalStationaryOpening (EarlyRoundedDefaults)
open PhysicalSelectedFilling (StageFilling)
open PhysicalSelectedTerminalBodies (Selected)
open PhysicalSelectedSource (Mounting mountedInputs mounted_admission)
open PhysicalStationaryLink (source)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalPolygonResidualSupport (Windows)
open ReleasedClockResolution (nativeOpeningReads)
open RadialEmissionBank (PhysicalSources FactorInputs)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)

set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  {Y : Body.Assignment f p} {μ : Measure Front.Fine}
  {incidents : IncidentCalibration.OnInputs a}
  {τ A q maxTime : ℝ} {δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
  {available : ℕ → PhysicalStationaryOpening.StageDesign → ℕ → Prop}
  {W : ∀ k, StageFilling B p τ k} {tests : StageTests.{u} B available} {hmax₀ : 0 < maxTime}
  (V : Selected (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀)
  (defaults : EarlyRoundedDefaults V.signed.tail) {n : ℕ}
  (charts : PhysicalShapeDyads.Family B n) (copy : Fin n)
  (hf : charts.floor ≤ B.clock.s.floor)
  (M : Mounting V defaults charts copy hf incidents)
  [SFinite (a.released.placement (r 0)).labelMeasure]
  [∀ key : Live B, IsSeparable (a.released.placement (r key.val.1)).labelMeasure]
  [∀ key : Live B, SFinite (a.released.placement (r key.val.1)).labelMeasure]

local notation "T" => V.signed.family defaults charts copy hf
local notation "U" => mountedInputs V defaults charts copy hf M
local notation "reads" => nativeOpeningReads incidents
local notation "G" => source reads U

/-- The finite default prefix still has to use admissible physical
slots. All selected late slots already satisfy these requirements. -/
def DefaultAdmission : Prop :=
  ∀ s : Live B, s.val.1 < V.signed.tail.floor →
    Windows s.val (G s).bodies.C ∧ SameArmGram T s (G s) ∧
      ∀ m, m ≤ ((T).table.atKey s).initial → IdleLaw.threshold s.val < IdleLaw.mass s.val m →
        LargeBodyReads.Separation s.val (IdleLaw.mass s.val m) (G s).bodies.C

variable (hEarly : DefaultAdmission V defaults charts copy hf M)

local notation "verified" => mounted_admission V defaults charts copy hf M reads hEarly

/-- The same finite defaults and selected body determine admission for the
native energy-stable construction. -/
def admission (IZ : Iso x.H x.H)
    (Z : ∀ s : Live B, EmissionSpace.Copies p ((T).table.atKey s).initial
      (G s).bodies.τ (G s).bodies.C ((T).table.atKey s).d ((T).table.atKey s).polygonShapes IZ) :
    PhysicalNativeEnergyLink.Admission T G IZ :=
  ⟨fun s => (verified s).2.1, fun s => (verified s).2.2.1, Z,
    fun s => (verified s).1, fun s => (verified s).2.2.2⟩

end QG.Scalar.Microscopic.PhysicalSelectedNativeLink
