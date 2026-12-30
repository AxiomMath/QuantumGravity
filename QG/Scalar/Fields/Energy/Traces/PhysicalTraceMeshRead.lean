import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceInstalled
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The literal translated mesh on the screened amplitude Hilbert space. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
  NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol NativePairCoherent
open ScalarModel.BH (Schedule units)
open Dirichlet (xNorm_zero_eq_normAmp)
open private amplitude_translated normAmp_translate_exact
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private nativeCollar_xWeight_zero nativeCollar_amplitude_band
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

variable {s : Schedule} {j : ℕ}

private def physicalTrace_meshSynthesis (S : Stage s j) :
    (Fin S.modes.d → ℂ) →ₗ[ℂ] NativeCollarEnergySpace S :=
  (nativeCollarEnergyCoordinates S).toLinearEquiv.toLinearMap.comp S.mesh.mulVecLin

/-- Translate each original mesh test in the first argument of the
Lebesgue pairing, then apply the installed matrix and weighted synthesis. -/
def physicalTrace_meshRead (S : Stage s j) (g : Fin S.modes.d → Amp)
    (y : Space3) : RealFrameAmbient →L[ℂ] NativeCollarEnergySpace S := by
  classical
  exact ∑ i, (innerSL ℂ (ampLp (DS.translate (-y) (g i)))).smulRight
    (physicalTrace_meshSynthesis S (Pi.single i 1))

theorem physicalTrace_meshRead_apply (S : Stage s j) (g : Fin S.modes.d → Amp)
    (hg : ∀ i, Amplitude (g i)) (y : Space3) {z : Amp} (hz : Amplitude z) :
    physicalTrace_meshRead S g y (ampLp z) =
      physicalTrace_meshSynthesis S (fun i => pairAmp (g i) (DS.translate y z)) := by
  classical
  simp only [physicalTrace_meshRead, sum_apply, smulRight_apply, innerSL_apply_apply,
    ampLp_inner (amplitude_translated (hg _) _ ) hz, pairAmp_translate_probe]
  simp_rw [← map_smul, ← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem physicalTrace_meshRead_continuous (S : Stage s j) (g : Fin S.modes.d → Amp)
    (hg : ∀ i, Amplitude (g i)) : Continuous (physicalTrace_meshRead S g) := by
  classical
  unfold physicalTrace_meshRead
  refine continuous_finsetSum _ (fun i _ => ?_)
  let C := ContinuousLinearMap.smulRightL ℂ RealFrameAmbient (NativeCollarEnergySpace S)
  have hC : Continuous (fun D : RealFrameAmbient →L[ℂ] ℂ =>
      C D (physicalTrace_meshSynthesis S (Pi.single i 1))) :=
    (ContinuousLinearMap.apply ℂ _ (physicalTrace_meshSynthesis S (Pi.single i 1))).continuous.comp
      C.continuous
  exact hC.comp ((innerSL ℂ).continuous.comp
    ((ampLp_translate_continuous (hg i)).comp continuous_neg))

/-- The actual native projection in the real screened white chart. -/
def physicalTrace_amplitudeMap (S : Stage s j) (y : Space3) :
    screenSpace →L[ℝ] NativeCollarEnergySpace S :=
  ((physicalTrace_meshRead S S.modes.b y).restrictScalars ℝ).comp screenSpace.subtypeL

theorem physicalTrace_amplitudeMap_apply (S : Stage s j) (y : Space3) (w : screenSpace) :
    physicalTrace_amplitudeMap S y w =
      nativeCollarProjectedLabel S (DS.translate y (frameRep w)) := by
  change physicalTrace_meshRead S S.modes.b y (w : RealFrameAmbient) = _
  calc
    _ = physicalTrace_meshRead S S.modes.b y (ampLp (frameRep w)) :=
      congrArg (physicalTrace_meshRead S S.modes.b y) (screen_rep w).symm
    _ = _ := physicalTrace_meshRead_apply S S.modes.b S.modes.valid y (screen_valid w)

theorem physicalTrace_amplitudeMap_continuous (S : Stage s j) :
    Continuous (physicalTrace_amplitudeMap S) := by
  exact ((restrictScalarsL ℂ RealFrameAmbient (NativeCollarEnergySpace S) ℝ ℝ).continuous.comp
    (physicalTrace_meshRead_continuous S S.modes.b S.modes.valid)).clm_comp continuous_const

theorem physicalTrace_amplitudeMap_measurable (S : Stage s j) :
    AEStronglyMeasurable (physicalTrace_amplitudeMap S) volume :=
  (physicalTrace_amplitudeMap_continuous S).comp_aestronglyMeasurable aestronglyMeasurable_id

/-- The amplitude-to-energy price is just the upper edge of the original
mesh band and its amplitude contraction. It is independent of the input,
translation, mesh rank and lower edge. -/
theorem physicalTrace_amplitudeMap_norm_le (S : Stage s j) (y : Space3) :
    ‖physicalTrace_amplitudeMap S y‖ ≤ Real.sqrt (units.hbar * (2 * s.band j)) := by
  apply opNorm_le_bound _ (Real.sqrt_nonneg _) (fun w => ?_)
  rw [physicalTrace_amplitudeMap_apply, nativeCollarProjectedLabel, nativeCollarEnergyCoordinates_norm,
    xNorm_zero_eq_normAmp]
  let f := DS.translate y (frameRep w)
  let p := projectCoefficients S (label S.modes f)
  let K : Set Space3 := {k | ‖k‖ ≤ 2 * s.band j}
  let m (k : Space3) := Real.sqrt (units.hbar * ‖k‖)
  have hm : Measurable m := by dsimp [m]; fun_prop
  have hK : MeasurableSet K := measurableSet_le measurable_norm measurable_const
  have hEq : toEnergy units (amplitude S p) = weightedAmp (amplitude S p) (K.indicator m) := by
    funext k
    by_cases hk : k ∈ K
    · simp only [toEnergy, weightedAmp, K, m, Set.indicator_of_mem hk]
    · have hB : 2 * s.band j < ‖k‖ := lt_of_not_ge hk
      simp only [toEnergy, weightedAmp, Set.indicator_of_notMem hk,
        nativeCollar_amplitude_band S p k hB, smul_zero]
  have hB (k : Space3) :
      |K.indicator m k| ≤ Real.sqrt (units.hbar * (2 * s.band j)) * bracket k ^ 0 := by
    rw [pow_zero, mul_one]
    by_cases hk : k ∈ K
    · rw [Set.indicator_of_mem hk, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk units.quantum.le)
    · rw [Set.indicator_of_notMem hk, abs_zero]
      positivity
  change normAmp (toEnergy units (amplitude S p)) ≤ _ * ‖w‖
  rw [hEq]
  have hX : X 0 (amplitude S p) := by
    simpa only [X, nativeCollar_xWeight_zero] using amplitude_valid S p
  have hw : normAmp (frameRep w) = ‖w‖ :=
    (ampLp_norm (screen_valid w)).symm.trans (congrArg (fun u : RealFrameAmbient => ‖u‖) (screen_rep w))
  refine (weighted_amplitude_of_X hX (hm.indicator hK) hB).2.trans ?_
  rw [xNorm_zero_eq_normAmp]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  change normAmp (S.project f) ≤ ‖w‖
  exact (S.normControl f (amplitude_translated (screen_valid w) y)).trans_eq
    ((normAmp_translate_exact _ y).trans hw)

end QG.Scalar.Fields
