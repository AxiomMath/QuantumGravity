import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasQuantitativeNative
import QG.Scalar.Integration.Calibration.RegisteredPreparedHeatBias
import QG.Scalar.Geometry.CalibrationNative.NativeProbeUniformPrice

/-! The quantitative native heat price and the registered physical reads. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Spectral QG.Canonical QG.Canonical.BH
  QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol
  NativeRadialRatio NativeProbeRegularity NativePlaneLocality
open QG.Scalar.Integration QG.Canonical.ClockMargins
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

variable {c : Constants} {x : Realized c} {F : Sectors x.H} {s : Schedule} {j : ℕ}

/-- The installed physical rows, with their original wide window and
annular support. They determine the rest of the registered stage once
the quantitative native symbol is available. -/
structure ScheduledHeatRows (x : Realized c) (F : Sectors x.H) (S : Stage s j) where
  wide : Plateau
  taper : ℝ → ℝ
  measurable_taper : Measurable taper
  rows : RegularCutPairAnalysis x.H (Fin S.count)
  lower : ℝ
  support : ∀ i q p, q ∉ regularRemovalAnnulus c s j lower →
    dilate (length c (r j)) (S.probe i) q p = 0
  realizes : RegularCutPairRealizes F c s j wide
    (fun i => dilate (length c (r j)) (S.probe i)) rows

/-- A pointwise probe bound integrated with Fourier Lebesgue measure.
The radius ratio is exact in the scalar native Fourier norm. -/
def regularHeatScheduled_probeMassPrice (S : Stage s j) (R : ℝ) (y : Amp) : ℝ :=
  (S.count : ℝ) ^ 2 * ∑ i : Fin S.count,
    (2 * Real.pi) ^ 3 * (lpNorm (fun k => S.probe i k sc) ⊤ volume) ^ 2 *
      (lpNorm (fun k => S.probe i k sc) 2 volume) ^ 2 *
      ((R / r j) ^ 4 * (lpNorm (fun k => toAmp units y k sc) 2 volume) ^ 4)

theorem regularHeatScheduled_probeMass_le (S : Stage s j) {R : ℝ} (hR : 0 < R) {y : Amp}
    (hy : Amplitude (toAmp units y)) :
    (∫ a, nativeTranslatedProbeWeight S (native R j y) a) ≤
      regularHeatScheduled_probeMassPrice S R y := by
  let v : Fin 0 → Amp := Fin.elim0
  obtain ⟨hW, _, hBound, hJets⟩ := native_probePower_sq_explicit_price S hR hy
    (v := v) (fun i => i.elim0)
  have hDefault : (default : Option (Fin 0)) = none := rfl
  have hTransform (a : Space3) :
      nativeTranslatedProbeWeight S (native R j y) a ≤
        (S.count : ℝ) ^ 2 * ∑ i : Fin S.count,
          ‖pairAmp (S.probe i) (scalar (DS.translate a (native R j y)))‖ ^ 4 := by
    have h := hJets 0 0 (mem_closedBall_self (by norm_num)) a
    rw [norm_iteratedFDeriv_zero] at h
    simpa [nativeTranslatedProbeWeight, nativePlane_eq_affine, hDefault] using h
  have hInt := integrable_native_probe_square S (amplitude_native hR j hy)
  have hW' : Integrable (fun a : Space3 => ∑ i : Fin S.count,
      ‖pairAmp (S.probe i) (scalar (DS.translate a (native R j y)))‖ ^ 4) := by
    simpa [hDefault] using hW
  have hBound' :
      (∫ a : Space3, ∑ i : Fin S.count,
        ‖pairAmp (S.probe i) (scalar (DS.translate a (native R j y)))‖ ^ 4) ≤
        ∑ i : Fin S.count,
          (2 * Real.pi) ^ 3 * (lpNorm (fun k => S.probe i k sc) ⊤ volume) ^ 2 *
            (lpNorm (fun k => S.probe i k sc) 2 volume) ^ 2 *
            ((R / r j) ^ 4 * (lpNorm (fun k => toAmp units y k sc) 2 volume) ^ 4) := by
    simpa [hDefault] using hBound
  calc
    _ ≤ ∫ a : Space3, (S.count : ℝ) ^ 2 * ∑ i : Fin S.count,
          ‖pairAmp (S.probe i) (scalar (DS.translate a (native R j y)))‖ ^ 4 :=
      integral_mono hInt (hW'.const_mul _) hTransform
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hBound' (sq_nonneg _)

/-- The unprojected probe mass is bounded on every active radius interval
by the original probe norms and the undilated Fourier amplitude cap. -/
theorem regularHeatScheduled_probeMassPrice_le (S : Stage s j) {R C : ℝ}
    (hActive : active R j) {y : Amp} (hy : Amplitude (toAmp units y))
    (hNorm : normAmp (toAmp units y) ≤ C) :
    regularHeatScheduled_probeMassPrice S R y ≤
      (S.count : ℝ) ^ 2 * ∑ i : Fin S.count,
        (2 * Real.pi) ^ 3 * (lpNorm (fun k => S.probe i k sc) ⊤ volume) ^ 2 *
          (lpNorm (fun k => S.probe i k sc) 2 volume) ^ 2 * (4 ^ 4 * C ^ 4) := by
  have hRatio := active_ratio R j hActive
  have hScalar := (normAmp_scalar_part_le hy).trans hNorm
  rw [normAmp_scalar_eq_lpNorm hy] at hScalar
  unfold regularHeatScheduled_probeMassPrice
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
  · exact pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hRatio.1) hRatio.2 4
  · exact pow_le_pow_left₀ lpNorm_nonneg hScalar 4

/-- The registered derivative price uses the fourth derivative of the
unscaled symbol, the Gaussian dimension constant, and the unprojected
probe mass. Its physical Jacobian cancels in the integrated error. -/
def regularHeatScheduled_registeredPrice (S : Stage s j) (a b : ℝ) (M D : ℕ → ℝ)
    (R : ℝ) (y : Amp) : ℝ :=
  regularHeatNativeDerivativePrice S a b M D 4 * preparedHeatConstant S.modes *
    regularHeatScheduled_probeMassPrice S R y

theorem regularHeatScheduled_weightedFourth_le (S : Stage s j)
    (H : RegisteredPreparedHeatStage x F S) {a b : ℝ} {M D : ℕ → ℝ}
    (hFourth : (H.fourth : ℝ) = regularHeatNativeDerivativePrice S a b M D 4)
    {R : ℝ} (hR : 0 < R) {y : Amp} (hy : Amplitude (toAmp units y)) :
    H.weightedFourth (native R j y) ≤ regularHeatScheduled_registeredPrice S a b M D R y := by
  unfold RegisteredPreparedHeatStage.weightedFourth regularHeatScheduled_registeredPrice
  rw [← hFourth]
  have hConst : 0 ≤ preparedHeatConstant S.modes := by unfold preparedHeatConstant; positivity
  exact mul_le_mul_of_nonneg_left (regularHeatScheduled_probeMass_le S hR hy)
    (mul_nonneg H.fourth.coe_nonneg hConst)

end QG.Scalar.Fields
