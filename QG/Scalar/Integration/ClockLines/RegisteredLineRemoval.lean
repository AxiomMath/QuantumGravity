import QG.Scalar.Integration.ClockLines.RegisteredLineJetError
import QG.Scalar.Integration.ClockLines.RegisteredLineFitSeed

/-! Use the localized complementary jet in both crossed terms of the
physical wide removal. The fit and the correction share one analysis. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Witness Fields QG.Scalar.Geometry
open Canonical.BH.FractionSymbol
open PhysicalCorrectionCappedRemoval PhysicalCorrectionVectorCoherent
open PhysicalCorrectionSeed PhysicalEnergyWindow
open NativeTranslatedPairFit NativeCountPair Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ}
  {L : LineLaunch D N} {c : Constants} {wide : Plateau}

variable (K : LineCorrection L c)

local notation "Q" => completedSectors

private theorem symbol_support {j : ℕ} (S : Stage (D.schedule N) j) :
    let hb := registeredCorrection_commonClock_band D N j
    let U := L.localized K.H j
    Continuous (physicalTraceRegisteredCorrectionScalar c S hb U) ∧
      HasCompactSupport (physicalTraceRegisteredCorrectionScalar c S hb U) ∧
      Integrable (physicalTraceRegisteredCorrectionVector c S hb U) := by
  intro hb U
  obtain ⟨hf, hK, hg, hc⟩ := physicalTrace_registeredCorrection_support c S hb U
    ((K.localSmooth j).of_le (by decide)) (3/2) (fun _ h => L.localized_zero K.H h)
  exact ⟨hf, hK, hg.integrable_of_hasCompactSupport hc⟩

def LineCorrection.scalar {j : ℕ} (S : Stage (D.schedule N) j) : Op completedHilbert :=
  NativeAntiWickOperator.operator (completedSectors.fock 1)
    (registeredAntiWickModes c j (nativeRadialScalarStage S).modes)
    (physicalTraceRegisteredCorrectionScalar c S (registeredCorrection_commonClock_band D N j)
      (L.localized K.H j)) (symbol_support K S).1 (symbol_support K S).2.1

def LineCorrection.vector {j : ℕ} (S : Stage (D.schedule N) j) :
    completedHilbert.E →L[ℂ] RemovalSpace :=
  vectorIntegral Q (registeredAntiWickModes c j (nativeRadialScalarStage S).modes)
    (physicalTraceRegisteredCorrectionVector c S (registeredCorrection_commonClock_band D N j)
      (L.localized K.H j)) (symbol_support K S).2.2

def LineCorrection.seed (W : LineWide L c wide)
    (B : ℕ → completedHilbert.E →L[ℂ] RemovalSpace) (j : ℕ) : Op completedHilbert :=
  correctionSeed Q c.hbar (length c (r j)) (K.scalar (W.stage j)) (B j)
    (K.vector (W.stage j)) (W.rows j)

/-- The cap on the extra removed label is exact on every translated
pair output, at every residual arity. -/
structure LineRemoval (K : LineCorrection L c) (W : LineWide L c wide) where
  B : ℕ → completedHilbert.E →L[ℂ] RemovalSpace
  capped : ∀ j, ‖B j‖ ≤ Real.sqrt (2 * wide.edge j)
  wave : ∀ j i k v, ∀ᵐ y : Space3 ∂volume, ∀ n,
    let u := spatialTranslation Q c.hbar y (W.rows j i k v y)
    (B j u n : Boson.Removal.Modes 1 × Boson.Removal.Modes n → ℂ)
      =ᵐ[(Boson.Removal.dm 1).prod (Boson.Removal.dm n)]
      weightedWave Q (activeWeight c (D.schedule N) j) u n
  adjoint : ∀ j, IsSelfAdjoint (K.seed W B j)
  price : subpower atTop r (fun j => ‖K.seed W B j‖) 0
  scalarPrice : subpower atTop r (fun j => ‖K.scalar (W.stage j)‖) 0
  vectorPrice : subpower atTop r (fun j => ‖K.vector (W.stage j)‖) 0

open private tubeRatio_subpower_const tubeRatio_subpower_mul from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

/-- Apply the physical capped removal to the aperture-normalized
symbol. Inert rows have empty pair sums. -/
theorem LineCorrection.removal (W : LineWide L c wide) : Nonempty (LineRemoval K W) := by
  obtain ⟨C₀, C₁, _, _, slow₀, slow₁, _, value, slope, _⟩ := K.bounds
  obtain ⟨_, _, _, B, adj, price, caps⟩ := physicalTrace_registeredCorrection_seed Q c
    W.stage wide W.lower W.positive W.support W.rows W.realizes
    (registeredCorrection_commonClock_band D N) (L.localized K.H)
    (fun j => (K.localSmooth j).of_le (by decide)) (fun _ => 3/2)
    (fun _ _ h => L.localized_zero K.H h) C₀ C₁ value slope slow₀ slow₁ W.slow W.probes
  exact ⟨⟨B, fun j => (caps j).2.2.1, fun j => (caps j).2.2.2, adj, price,
    tubeRatio_subpower_of_paid_le slow₀ (.of_forall fun j => ⟨norm_nonneg _, (caps j).1⟩),
    tubeRatio_subpower_of_paid_le (tubeRatio_subpower_mul (tubeRatio_subpower_const (3/2)) slow₁)
      (.of_forall fun j => ⟨norm_nonneg _, (caps j).2.1⟩)⟩⟩

end QG.Scalar.Integration.RegisteredClockBlocks
