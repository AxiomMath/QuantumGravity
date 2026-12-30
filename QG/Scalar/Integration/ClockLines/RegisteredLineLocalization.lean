import QG.Scalar.Integration.ClockLines.RegisteredLineMargins
import QG.Scalar.Integration.ClockLines.RegisteredLineRawSecond
import QG.Scalar.Integration.ClockLines.RegisteredLineLocalizedSecond
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeFitTranslation
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceCorrectionOrbitGerm
import QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionCommonClockSeed

/-! Localize the actual four-term scalar before taking any mesh averages. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath native)
open Canonical.ClockMargins (referencePath)
open Fields QG.Scalar.Geometry
open private registeredCorrectionCollar_price from
  QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionSymbolPrices
open private tubeRatio_subpower_const from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ}

variable (L : LineLaunch D N)

def LineLaunch.scalarFit (j : ℕ) : SignedFreeNativeEnergy ((D.schedule N).band j) → ℝ :=
  physicalTraceNativeFitSymbol (L.V.stage j) (registeredCorrectionCollar L.V L.collar j)

variable (H : ∀ j, SignedFreeNativeEnergy ((D.schedule N).band j) → ℝ)

def LineLaunch.numerator (j : ℕ) :=
  let s := D.schedule N
  physicalTraceNativeCorrection ((s.slow s.band (by simp)).2.2 j).le
    (fun e => s.χ j (r j * e)) (L.scalarFit j) (H j)

def LineLaunch.localized (j : ℕ) :=
  let s := D.schedule N
  physicalTraceNativeLocalizedCorrection (nativeRadialScalarStage (L.V.stage j))
    ((s.slow s.band (by simp)).2.2 j).le (fun e => s.χ j (r j * e)) (L.scalarFit j) (H j) (L.δ j) 2

/-- The three prices control the scalar operator, the vector integral,
and the derivative of the variation in the omitted directions. -/
theorem LineLaunch.localized_price
    (hH : ∀ j, ContDiff ℝ 2 (H j))
    (W C₂ : ℕ → ℝ) (hW : subpower atTop r W 0) (hC₂ : subpower atTop r C₂ 0)
    (hWhite : ∀ j z, ‖z‖ ≤ 2 → ‖H j z‖ ≤ W j ∧ ‖fderiv ℝ (H j) z‖ ≤ W j ∧
      ‖iteratedFDeriv ℝ 2 (H j) z‖ ≤ C₂ j)
    (hOff : ∀ j z, 2 < ‖z‖ → L.numerator H j z = 0)
    (J₀ J₁ : ℕ → ℝ) (h₀ : subpower atTop r J₀ 0) (h₁ : subpower atTop r J₁ 0)
    (value : ∀ j z, |L.numerator H j z| ≤ J₀ j)
    (slope : ∀ j z, ‖fderiv ℝ (L.numerator H j) z‖ ≤ J₁ j) :
    (∀ j, ContDiff ℝ 3 (L.scalarFit j)) ∧ (∀ j, ContDiff ℝ 2 (L.localized H j)) ∧
      ∃ P₀ P₁ P₂ : ℕ → ℝ,
        (∀ j, 0 ≤ P₀ j ∧ 0 ≤ P₁ j ∧ 0 ≤ P₂ j) ∧
        subpower atTop r P₀ 0 ∧ subpower atTop r P₁ 0 ∧ subpower atTop r P₂ 0 ∧
        (∀ j z, |L.localized H j z| ≤ P₀ j) ∧ (∀ j z, ‖fderiv ℝ (L.localized H j) z‖ ≤ P₁ j) ∧
        (∀ j z, ‖iteratedFDeriv ℝ 2 (L.localized H j) z‖ ≤ P₂ j) := by
  let s := D.schedule N
  have hGate : s.χ = dyadicGate s.floor := (D.timing N).2.2.2.2.2.1
  let χ j (e : ℝ) := s.χ j (r j * e)
  let hb (j : ℕ) := ((s.slow s.band (by simp)).2.2 j).le
  obtain ⟨_, _, hχ⟩ := correction_dyadicGate_native s.floor
  let price j := physicalTraceNativeFitPrice (L.V.stage j) (L.collar.price j) 2
  have hSlow := physicalTrace_registered_fit_price_subpower L.V L.collar (tubeRatio_subpower_const 2)
  have hJets (j : ℕ) := physicalTraceNativeFitSymbol_jets (b := s.band j) (L.V.stage j)
    (registeredCorrectionCollar L.V L.collar j)
    ((registeredCorrectionCollar_price L.V L.collar j).1.of_le (by decide)) (L.collar.price j)
    (fun m hm => (registeredCorrectionCollar_price L.V L.collar j).2 m (hm.trans (by decide)))
  have hFit (j : ℕ) (z : SignedFreeNativeEnergy (s.band j)) (hz : ‖z‖ ≤ 2)
      (m : ℕ) (hm : m ≤ 3) : ‖iteratedFDeriv ℝ m (L.scalarFit j) z‖ ≤ price j := by
    apply ((hJets j).2 m hm z).trans
    dsimp only [price, physicalTraceNativeFitPrice]
    have hR : 0 ≤ 1 + ‖z‖ := by positivity
    gcongr
  have hF (j : ℕ) : ContDiff ℝ 3 (L.scalarFit j) := (hJets j).1
  obtain ⟨J₂, h₂, second⟩ :=
    lineRaw_second_subpower s hGate hb L.scalarFit H price W C₂ hSlow hW hC₂ hF hH hFit hWhite hOff
  obtain ⟨B, probes, aperture, multiplier⟩ := L.prices
  let C (j : ℕ) : NativeCollarBankCostThrough 4 (nativeRadialScalarStage (L.V.stage j)) 4 :=
    (B j).installed ⟨rfl, fun _ => rfl, rfl, rfl⟩
  refine ⟨hF, lineLocalizedCorrection_second_price (fun j => nativeRadialScalarStage (L.V.stage j))
    hb χ L.scalarFit H ?_ hF hH L.δ (fun j => (L.δ_bounds j).1) (fun j => (L.δ_bounds j).2.1)
    C L.δ_slow L.edge_slow L.collar.profileSlow probes aperture multiplier
    J₀ J₁ J₂ h₀ h₁ h₂ value slope second⟩
  intro j
  unfold χ
  rw [hGate]
  exact (hχ j).1

/-- Translation preserves both differentiated cutoff terms as well as
the contraction at the original, unprojected energy label. -/
theorem LineLaunch.numerator_translate (hF : ∀ j, ContDiff ℝ 3 (L.scalarFit j))
    (hH : ∀ j y z, H j (physicalTrace_translateNativeEnergy ((D.schedule N).band j) y z) = H j z)
    (j : ℕ) (y : Space3) (z : SignedFreeNativeEnergy ((D.schedule N).band j)) :
    L.numerator H j (physicalTrace_translateNativeEnergy ((D.schedule N).band j) y z) =
      L.numerator H j z := by
  unfold numerator physicalTraceNativeCorrection
  rw [physicalTrace_nativeTranslate_norm, hH j y z,
    physicalTrace_nativeCutoffTerms_translate _ _ (L.scalarFit j)
      ((hF j).differentiable (by decide)) y (physicalTrace_nativeFitSymbol_translate _ _ y) z]

theorem LineLaunch.numerator_zero {j : ℕ} {z : SignedFreeNativeEnergy ((D.schedule N).band j)}
    (hz : 3 / 2 < ‖z‖) : L.numerator H j z = 0 := by
  obtain ⟨_, _, hχ⟩ := correction_dyadicGate_native (D.schedule N).floor
  let s := D.schedule N
  refine (physicalTrace_nativeCorrection_eq_zero_of_radius ((s.slow s.band (by simp)).2.2 j).le
    (fun e => (D.schedule N).χ j (r j * e)) (L.scalarFit j) (H j) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    ?_ hz).1
  intro e he
  rw [(D.timing N).2.2.2.2.2.1]
  exact (hχ j).2.1 e (by linarith)

theorem LineLaunch.localized_zero {j : ℕ} {z : SignedFreeNativeEnergy ((D.schedule N).band j)}
    (hz : 3 / 2 < ‖z‖) : L.localized H j z = 0 := by
  have h := L.numerator_zero H hz
  unfold numerator at h
  unfold localized physicalTraceNativeLocalizedCorrection
  rw [h, zero_div, mul_zero, mul_zero]

/-- The extra annular factor and the normalizer cancel on a neighborhood
of every admitted label. Beyond the plateau both integrands vanish. -/
theorem LineLaunch.orbit_germ (j : ℕ)
    (hMove : ∀ y z, L.numerator H j (physicalTrace_translateNativeEnergy
      ((D.schedule N).band j) y z) = L.numerator H j z)
    {z : SignedFreeNativeEnergy ((D.schedule N).band j)}
    (hD : 2 * L.δ j < physicalTraceNativeNormalizer (nativeRadialScalarStage (L.V.stage j)) z) :
    let s := D.schedule N
    (fun w => ∫ y : Space3, physicalTrace_installedExteriorWeight (nativeRadialScalarStage (L.V.stage j)) w y *
      L.localized H j (physicalTrace_translateNativeEnergy (s.band j) y w)) =ᶠ[𝓝 z]
        L.numerator H j := by
  intro s
  by_cases hz : ‖z‖ < 2
  · exact physicalTrace_nativeLocalizedCorrection_orbit_germ _ _ _ _ _ (L.δ_bounds j).1 hz hD hMove
  have ht : 3 / 2 < ‖z‖ := by linarith
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds ht] with w hw
  have hZero (y : Space3) :
      L.localized H j (physicalTrace_translateNativeEnergy (s.band j) y w) = 0 :=
    L.localized_zero H (by rw [physicalTrace_nativeTranslate_norm]; exact hw)
  simp only [hZero, mul_zero, integral_zero, L.numerator_zero H hw]

end QG.Scalar.Integration.RegisteredClockBlocks
