import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeMeshKernel
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledRatioPrice
import QG.Scalar.Fields.Energy.Traces.RegularEnergyActiveCoordinates
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearFit

/-! Quantitative localization of the ADM energy after subtracting its native free part. -/

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol

/-- The native energy uses the local stationary energy minus its tapered
free value. At every covered projected label the compact extension is
the literal energy quotient. On a translated orbit it reads the exact
classical fitted energy with the original exterior probe weight. -/
theorem regularEnergyPreparedScalar_scheduled_symbol {s : Schedule} {j : ℕ}
    (S : Stage s j) (F : Amp → ℝ) {U : Set (MeshSpace S.modes)} (hU : IsCompact U)
    {a b δ A : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hA : 0 ≤ A)
    (k : ℕ) (M P : ℕ → ℝ) (hM₀ : ∀ n, 0 ≤ M n) (hP₀ : ∀ n, 0 ≤ P n) :
    let E := regularEnergyNativeFree S
    let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    let V := closure (projectCoefficients S '' active)
    let I := thickening (4 * a) V
    let G := fun p : Coeff S => F (amplitude S p) - E (amplitude S p)
    let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
    ContDiffOn ℝ k G I →
    (∀ p ∈ I, δ ≤ aperture S p) →
    (∀ n, 1 ≤ n → n ≤ k → ∀ p ∈ I, ‖iteratedFDeriv ℝ n (aperture S) p‖ ≤ A ^ n) →
    (∀ n ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ n G p‖ ≤ P n) →
    (∀ n ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) →
    ∃ B : MeshSpace S.modes → ℝ, ContDiff ℝ k B ∧ HasCompactSupport B ∧
      (∀ n ≤ k, ∀ w, ‖iteratedFDeriv ℝ n B w‖ ≤ regularHeatScheduled_profilePrice S
        (regularHeatScheduled_meshOrderPrice S.modes.d a) (regularHeatScheduled_meshOrderPrice S.modes.d b)
        M (regularHeatScheduledQuotientPrice δ A P) n) ∧
      (∀ w ∈ U, B w = Q (amplitude S (projectCoefficients S w))) ∧
      (∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → B w = 0) ∧
      (∀ z : Amp, (∀ y : Space3,
        S.edge < probePower S.probe (S.project (DS.translate y z)) →
        label S.modes (DS.translate y z) ∈ U) →
        E z + (∫ y : Space3, regularEnergyProbePower S.probe (DS.translate y z) ^ 2 *
          B (label S.modes (DS.translate y z))) = regularNativeEnergySymbol S.probe E Q S.project z) ∧
      (∀ w ∈ cthickening b U, projectCoefficients S w ∈ cthickening a V →
        B w = Q (amplitude S (projectCoefficients S w))) := by
  intro E active V I G Q hG hFloor hAperture hP hM
  let L := regularHeatScheduled_meshOrderPrice S.modes.d a
  let N := regularHeatScheduled_meshOrderPrice S.modes.d b
  let D := regularHeatScheduledQuotientPrice δ A P
  have hOpen : IsOpen I := isOpen_thickening
  have hAp := (aperture_contDiff S k).1.contDiffOn (s := I)
  obtain ⟨hQuot, hD₀, hD⟩ := regularHeatScheduled_quotient_bound hOpen hG hAp hδ hA
    hFloor P hP₀ hP hAperture
  obtain ⟨B, hB, hCompact, hBound, hValue, hZero, hPlateaux⟩ :=
    regularHeatScheduled_localized_symbol S (fun p => G p / aperture S p) hU ha hb k L N M D
      (regularHeatScheduled_meshOrderPrice_nonneg _ ha) (regularHeatScheduled_meshOrderPrice_nonneg _ hb)
      (regularHeatScheduled_meshCutoffsThrough ha k).1 ((regularHeatScheduled_meshCutoffsThrough hb k).2 U hU)
      hM₀ hD₀ hQuot hM hD
  have hQ (p : Coeff S) :
      Q (amplitude S p) = regularHeatNativeMultiplier S p * (G p / aperture S p) := by
    simp only [Q, regularEnergyLocalQuotient, regularEnergyProbePower_eq_stage,
      regularEnergyNormalization_eq_stage, regularHeatNativeMultiplier, aperture, G]
  have hAgree (w : MeshSpace S.modes) (hw : w ∈ U) :
      B w = Q (amplitude S (projectCoefficients S w)) :=
    (hValue w hw).trans (hQ _).symm
  refine ⟨B, hB, hCompact, hBound, hAgree, hZero, ?_, fun w hw hp =>
    (hPlateaux w hw hp).trans (hQ _).symm⟩
  intro z hz
  unfold regularNativeEnergySymbol
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  let w := label S.modes (DS.translate y z)
  have hProjection : amplitude S (projectCoefficients S w) = S.project (DS.translate y z) := rfl
  change regularEnergyProbePower S.probe (DS.translate y z) ^ 2 * B w =
    regularEnergyProbePower S.probe (DS.translate y z) ^ 2 * Q (S.project (DS.translate y z))
  by_cases hy : S.edge < probePower S.probe (S.project (DS.translate y z))
  · rw [hAgree w (hz y hy), hProjection]
  · have hGate := le_of_not_gt hy
    have hBz := hZero w (by rwa [hProjection])
    simp only [hBz, mul_zero]
    rw [← hProjection, hQ]
    simp [regularHeatNativeMultiplier, hProjection, S.cutoffStep.2.2.2.1 _ hGate]

end QG.Scalar.Fields
