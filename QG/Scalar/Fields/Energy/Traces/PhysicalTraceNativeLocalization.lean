import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeCorrection
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceRegisteredJetEstimate
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasQuantitativeExtension

/-! The correction quotient on the upper energy band, with the original
annular cutoff and a separate energy-ball plateau. -/

noncomputable section
open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Topology
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open ScalarModel.BH (Schedule)
open QG.Canonical.BH.FractionSymbol hiding probePower
open NativeStageDifferentiation
open private energyProbeRead probePower probePower_eq from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledExteriorWeight
open private physicalTraceNativeCorrection_contDiff from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeCorrection

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}

private abbrev E (s : Schedule) (j : ℕ) := SignedFreeNativeEnergy (s.band j)

/-- Annular probe power on the entire upper-band energy chart. -/
def physicalTraceNativeAnnularPower (S : Stage s j) (z : E s j) : ℝ :=
  regularEnergyProbePower S.probe (signedFreeNativeEnergyRep z)

private theorem nativeAnnularPower_smooth (S : Stage s j) (n : ℕ) :
    ContDiff ℝ n (physicalTraceNativeAnnularPower S) := by
  have hEq (z : E s j) : physicalTraceNativeAnnularPower S z = probePower (energyProbeRead S) z 0 := by
    rw [probePower_eq]
    rw [translate_zero_amp]
    rfl
  simp only [funext hEq, probePower]
  exact ContDiff.sum fun i _ => ((energyProbeRead S i 0).contDiff).pow 2

/-- The same spatial normalizer as the native fitted energy, evaluated on
the upper-band input before mesh projection. -/
def physicalTraceNativeNormalizer (S : Stage s j) (z : E s j) : ℝ :=
  regularEnergyNormalization S.probe S.cutoff (signedFreeNativeEnergyRep z)

private def nativeNormalizerFloor (δ : ℝ) (u : ℝ) : ℝ :=
  δ + Real.smoothTransition ((u - δ) / δ) * (u - δ)

private theorem nativeNormalizerFloor_smooth (δ : ℝ) (n : ℕ) :
    ContDiff ℝ n (nativeNormalizerFloor δ) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const δ)).mul (contDiff_id.sub contDiff_const))

private theorem nativeNormalizerFloor_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    δ ≤ nativeNormalizerFloor δ u := by
  by_cases hu : u ≤ δ
  · simp [nativeNormalizerFloor,
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hδ.le)]
  · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (le_of_not_ge hu)))

private theorem nativeNormalizerFloor_eq {δ u : ℝ} (hδ : 0 < δ) (hu : 2 * δ ≤ u) :
    nativeNormalizerFloor δ u = u := by
  rw [nativeNormalizerFloor, Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith)),
    one_mul]
  ring

private def nativeEnergyPlateau {b : ℝ} (R : ℝ) (z : SignedFreeNativeEnergy b) : ℝ :=
  Real.smoothTransition (2 - ‖z‖ ^ 2 / R ^ 2)

private theorem nativeEnergyPlateau_smooth {b : ℝ} (R : ℝ) (n : ℕ) :
    ContDiff ℝ n (nativeEnergyPlateau (b := b) R) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.norm_sq ℝ).div_const _))

private theorem nativeEnergyPlateau_eq {b R : ℝ} (hR : 0 < R) {z : SignedFreeNativeEnergy b}
    (hz : ‖z‖ ≤ R) : nativeEnergyPlateau R z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h : ‖z‖ ^ 2 / R ^ 2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    (by simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) hz 2)
  linarith

private theorem nativeEnergyPlateau_zero {b R : ℝ} (hR : 0 < R) {z : SignedFreeNativeEnergy b}
    (hz : (3 / 2 : ℝ) * R < ‖z‖) : nativeEnergyPlateau R z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h := (le_div_iff₀ (sq_pos_of_pos hR)).mpr
    (show 2 * R ^ 2 ≤ ‖z‖ ^ 2 by
      nlinarith [pow_le_pow_left₀ (show 0 ≤ (3 / 2 : ℝ) * R by positivity) hz.le 2, sq_nonneg R])
  linarith

/-- The original annular localization with the complete native correction
in its numerator. -/
def physicalTraceNativeCorrectionQuotient (S : Stage s j) (hb : 0 ≤ s.band j)
    (χ : ℝ → ℝ) (F H : E s j → ℝ) (z : E s j) : ℝ :=
  S.cutoff (physicalTraceNativeAnnularPower S z) / physicalTraceNativeAnnularPower S z ^ 2 *
    (physicalTraceNativeCorrection hb χ F H z / physicalTraceNativeNormalizer S z)

/-- The literal localized numerator is the complete native correction.
The scalar profiles give an energy-ball plateau and regularize the
spatial normalizer only below its paid floor. -/
def physicalTraceNativeLocalizedCorrection (S : Stage s j) (hb : 0 ≤ s.band j) (χ : ℝ → ℝ)
    (F H : E s j → ℝ) (δ R : ℝ) (z : E s j) : ℝ :=
  nativeEnergyPlateau R z *
    (S.cutoff (physicalTraceNativeAnnularPower S z) / physicalTraceNativeAnnularPower S z ^ 2 *
      (physicalTraceNativeCorrection hb χ F H z /
        nativeNormalizerFloor δ (physicalTraceNativeNormalizer S z)))

/-- The extension is C² wherever the original normalizer is C² on the
larger energy ball. Only this larger ball meets the support of the plateau. -/
theorem physicalTrace_nativeLocalizedCorrection_contDiff (S : Stage s j) (hb : 0 ≤ s.band j)
    (χ : ℝ → ℝ) (F H : E s j → ℝ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hχ : ContDiff ℝ 4 χ) (hF : ContDiff ℝ 3 F) (hH : ContDiff ℝ 2 H)
    (hD : ContDiffOn ℝ 2 (physicalTraceNativeNormalizer S) (ball 0 (2 * R))) :
    ContDiff ℝ 2 (physicalTraceNativeLocalizedCorrection S hb χ F H δ R) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ ball (0 : E s j) (2 * R)
  · have hden := (nativeNormalizerFloor_smooth δ 2).contDiffAt.comp z
      (hD.contDiffAt (isOpen_ball.mem_nhds hz))
    have hpos := hδ.trans_le (nativeNormalizerFloor_le hδ (physicalTraceNativeNormalizer S z))
    exact (nativeEnergyPlateau_smooth R 2).contDiffAt.mul
      (((cutoff_div_sq_contDiff S 2).comp (nativeAnnularPower_smooth S 2)).contDiffAt.mul
        ((physicalTraceNativeCorrection_contDiff hb χ F H hχ hF hH).contDiffAt.div hden hpos.ne'))
  · have hnorm : (3 / 2 : ℝ) * R < ‖z‖ := by
      rw [mem_ball_zero_iff, not_lt] at hz
      linarith
    have hev : physicalTraceNativeLocalizedCorrection S hb χ F H δ R =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnorm] with w hw
      exact show physicalTraceNativeLocalizedCorrection S hb χ F H δ R w = 0 by
        rw [physicalTraceNativeLocalizedCorrection, nativeEnergyPlateau_zero hR hw, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Exact equality of germs on the admitted chart. The annular cutoff and
normalizer here are the original ones on the energy representative. -/
theorem physicalTrace_nativeLocalizedCorrection_germ (S : Stage s j) (hb : 0 ≤ s.band j)
    (χ : ℝ → ℝ) (F H : E s j → ℝ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    {z : E s j} (hz : ‖z‖ < R)
    (hD : ∀ᶠ w in 𝓝 z, 2 * δ ≤ physicalTraceNativeNormalizer S w) :
    physicalTraceNativeLocalizedCorrection S hb χ F H δ R =ᶠ[𝓝 z]
      physicalTraceNativeCorrectionQuotient S hb χ F H := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz, hD] with w hw hwD
  rw [physicalTraceNativeLocalizedCorrection, nativeEnergyPlateau_eq hR hw.le,
    nativeNormalizerFloor_eq hδ hwD, one_mul]
  rfl

/-- The literal annular cutoff makes the extension vanish as a germ
throughout the strictly inactive portion of the energy chart. -/
theorem physicalTrace_nativeLocalizedCorrection_inactive (S : Stage s j) (hb : 0 ≤ s.band j)
    (χ : ℝ → ℝ) (F H : E s j → ℝ) (δ R : ℝ) {z : E s j}
    (hz : physicalTraceNativeAnnularPower S z < S.edge) :
    physicalTraceNativeLocalizedCorrection S hb χ F H δ R =ᶠ[𝓝 z] 0 := by
  filter_upwards [(isOpen_lt (nativeAnnularPower_smooth S 0).continuous continuous_const).mem_nhds hz] with w hw
  change physicalTraceNativeLocalizedCorrection S hb χ F H δ R w = 0
  rw [physicalTraceNativeLocalizedCorrection, S.cutoffStep.2.2.2.1 _ hw.le, zero_div, zero_mul, mul_zero]

end QG.Scalar.Fields
