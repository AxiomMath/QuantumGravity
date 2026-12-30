import QG.Scalar.Integration.ClockLines.RegisteredLineAverage
import QG.Scalar.Integration.ClockLines.RegisteredLineFreeSeed
import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePairOperator
import QG.Scalar.Geometry.CalibrationNative.CalibrationFittedWidePair
import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionSeed
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPhysicalPair

/-! The three physical seeds. Translation changes the integration
variable, including when the correction's middle has two distinct
removal maps. The outer windows come after the symmetry average. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Witness Fields QG.Scalar.Geometry
open Scattering (RadialMotion)
open NativeAntiWickCoherent (MeshSpace)
open NativeCountPair NativeTranslatedPairFit PhysicalCorrectionSeed
open private regularWide_countPair from QG.Scalar.Geometry.CalibrationNative.CalibrationFittedWidePair

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable (c : Constants) {s : Schedule} {j : ℕ} {wide : Plateau}
  {ι : Type*} [Fintype ι] {probe : ι → Amp} {A : RegularCutPairAnalysis completedHilbert ι}

local notation "X" => (elementaryInputs c).witness
local notation "S" => completedSectors
local notation "U" => spatialTranslation S c.hbar

private theorem lineWidePair_translation
    (hA : RegularCutPairRealizes S c s j wide probe A) (M : Op completedHilbert) (y : Space3) :
    Function.Commute (fractionPairOperator M U (spatialTranslation_cont S c.hbar) A) (U y) :=
  linePairOperator_translation S c.quantum _ (regularWide_countPair S c s j wide probe A hA) y
    (lineWide_motion (x := X) S rfl (.spatial y) (s.band j) (r j) wide j) M

/-- The free term and the local coherent middle use the same wide cut. -/
theorem lineEnergy_motion (hA : RegularCutPairRealizes S c s j wide probe A)
    (P : DS.Modes) (taper : ℝ → ℝ) (htaper : Measurable taper) (B : MeshSpace P → ℝ)
    (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B) (m : RadialMotion) :
    Function.Commute (lineAverage S (regularTransportedEnergyFitSeed S P c s j
      c.hbar c.quantum taper htaper wide B hB hcomp A)) (m.act X) := by
  apply lineAverage_motion
  intro y
  rw [regularTransportedEnergyFitSeed_eq, regularPhysicalEnergyFit_translated_pairs]
  intro v
  change _ = U y (_ + _)
  rw [map_add, add_apply]
  exact congrArg₂ (· + ·)
    (lineFreeSeed_motion (x := X) S rfl (.spatial y) (s.band j) (r j) taper htaper wide j v)
    (lineWidePair_translation c hA _ y v)

/-- Both cross terms of the counterterm are transported inside the
same spatial integral as its scalar part. -/
theorem lineCorrection_motion (hA : RegularCutPairRealizes S c s j wide probe A)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : Op completedHilbert) (B V : completedHilbert.E →L[ℂ] K) (m : RadialMotion) :
    Function.Commute (lineAverage S (correctionSeed S c.hbar (length c (r j)) M B V A))
      (m.act X) := by
  apply lineAverage_motion
  intro y v
  change ((length c (r j))^3)⁻¹ • _ = U y (((length c (r j))^3)⁻¹ • _)
  rw [LinearMapClass.map_smul_of_tower]
  exact congrArg (((length c (r j))^3)⁻¹ • ·)
    (lineWidePair_translation c hA (correctionMiddle M B V) y v)

/-- The original sharp cap commutes before the physical volume
normalization and the smooth number windows. -/
theorem lineFractionSeed_motion
    (hA : CountPairRealizes S (countCap S c.hbar ((r j)^3)) (r j) probe A)
    (M : Op completedHilbert) (m : RadialMotion) :
    Function.Commute (lineAverage S (((length c (r j))^3)⁻¹ •
      fractionPairOperator M U (spatialTranslation_cont S c.hbar) A)) (m.act X) := by
  apply lineAverage_motion
  intro y v
  change ((length c (r j))^3)⁻¹ • _ = U y (((length c (r j))^3)⁻¹ • _)
  rw [LinearMapClass.map_smul_of_tower]
  exact congrArg (((length c (r j))^3)⁻¹ • ·) (linePairOperator_translation S c.quantum _ hA y
    (fun u => (spatialTranslation_countCap S c.hbar y _ u).symm) M v)

end QG.Scalar.Integration.RegisteredClockBlocks
