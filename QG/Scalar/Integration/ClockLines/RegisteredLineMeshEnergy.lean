import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarRegisteredThrough
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarGrowth
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledGeometry

/-! The installed collar reads the projected Gaussian mesh in energy norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Fields Canonical.BH.FractionSymbol
open QG.Scalar.Geometry (weighted_amplitude_of_X)
open Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open Geometry.NativeAntiWickCoherent (MeshSpace label)
open Geometry.NativeAperture (amplitude amplitude_valid)
open Geometry.NativeMeshInputSymbol (projectCoefficients)
open private nativeCollar_xWeight_zero nativeCollar_amplitude_band
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy
open private nativeCollar_sqrt_subpower from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarGrowth
open private tubeRatio_subpower_const tubeRatio_subpower_mul
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

set_option autoImplicit false

variable {s : Schedule} {j : ℕ}

/-- Project the Gaussian mesh with the installed matrix and express the
result in the native Fourier energy coordinates. -/
def lineMeshEnergy (S : Stage s j) : MeshSpace S.modes →L[ℝ] NativeCollarEnergySpace S :=
  ((nativeCollarEnergyCoordinates S).toContinuousLinearMap.restrictScalars ℝ).comp
    (regularHeatMeshProjection S)

/-- On amplitude labels the map is the projected label of the installed collar. -/
theorem lineMeshEnergy_label (S : Stage s j) (z : Amp) :
    lineMeshEnergy S (label S.modes z) = nativeCollarProjectedLabel S z := rfl

/-- The energy weight on the original mesh band gives a radius bound
independent of the dimension of the mesh. -/
theorem lineMeshEnergy_norm_le (S : Stage s j) :
    ‖lineMeshEnergy S‖ ≤ Real.sqrt (units.hbar * (2 * s.band j)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro w
  let p := projectCoefficients S w
  change ‖nativeCollarEnergyCoordinates S p‖ ≤ _ * ‖w‖
  rw [nativeCollarEnergyCoordinates_norm, xNorm_zero_eq_normAmp]
  let K : Set Space3 := {k | ‖k‖ ≤ 2 * s.band j}
  let weight (k : Space3) := Real.sqrt (units.hbar * ‖k‖)
  have hMeas : Measurable weight := by dsimp [weight]; fun_prop
  have hK : MeasurableSet K := measurableSet_le measurable_norm measurable_const
  have hEq : toEnergy units (amplitude S p) = weightedAmp (amplitude S p) (K.indicator weight) := by
    funext k
    by_cases hk : k ∈ K
    · simp only [toEnergy, weightedAmp, weight, indicator_of_mem hk]
    · simp only [toEnergy, weightedAmp, indicator_of_notMem hk,
        nativeCollar_amplitude_band S p k (lt_of_not_ge hk), smul_zero]
  have hBound (k : Space3) :
      |K.indicator weight k| ≤ Real.sqrt (units.hbar * (2 * s.band j)) * bracket k ^ 0 := by
    rw [pow_zero, mul_one]
    by_cases hk : k ∈ K
    · rw [indicator_of_mem hk, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk units.quantum.le)
    · rw [indicator_of_notMem hk, abs_zero]
      exact Real.sqrt_nonneg _
  have hX : X 0 (amplitude S p) := by
    simpa only [X, nativeCollar_xWeight_zero] using amplitude_valid S p
  rw [hEq]
  refine (weighted_amplitude_of_X hX (hMeas.indicator hK) hBound).2.trans ?_
  rw [xNorm_zero_eq_normAmp]
  exact mul_le_mul_of_nonneg_left (regularHeatScheduled_projected_amplitude_le S w)
    (Real.sqrt_nonneg _)

/-- The mesh-to-energy operator norms are subpower on any family of installed stages. -/
theorem lineMeshEnergy_subpower (S : ∀ j, Stage s j) :
    subpower atTop r (fun j => ‖lineMeshEnergy (S j)‖) 0 := by
  have hBand := (s.slow s.band (by simp)).2.1
  apply tubeRatio_subpower_of_paid_le
    (nativeCollar_sqrt_subpower (tubeRatio_subpower_mul (tubeRatio_subpower_const units.hbar)
      (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) hBand)))
  exact Eventually.of_forall fun j => ⟨norm_nonneg _, lineMeshEnergy_norm_le (S j)⟩

/-- Pulling the installed collar back to the Gaussian mesh multiplies
the order-`m` derivative price by the `m`th power of the map norm. -/
theorem lineMeshEnergy_pullback {J : ℝ} {a : Canonical.BH.Pair J}
    {V : RegisteredFractionInstallation a s} {F : ℕ → Amp → ℝ}
    (B : NativeCollarInstallationThrough 4 a V F) (j : ℕ) :
    ContDiff ℝ 4 (B.extension j ∘ lineMeshEnergy (V.stage j)) ∧
      ∀ m ≤ 4, ∀ w : MeshSpace (V.stage j).modes,
        ‖iteratedFDeriv ℝ m (B.extension j ∘ lineMeshEnergy (V.stage j)) w‖ ≤
          B.price j m * ‖lineMeshEnergy (V.stage j)‖ ^ m := by
  let L := lineMeshEnergy (V.stage j)
  have hSmooth : ContDiff ℝ 4 (B.extension j) := B.smooth j
  refine ⟨hSmooth.comp L.contDiff, ?_⟩
  intro m hm w
  change ‖iteratedFDeriv ℝ m (B.extension j ∘ L) w‖ ≤ B.price j m * ‖L‖ ^ m
  rw [L.iteratedFDeriv_comp_right hSmooth w (by exact_mod_cast hm)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ m (B.extension j) (L w)‖ * ‖L‖ ^ m := by
      simpa using (iteratedFDeriv ℝ m (B.extension j) (L w)).norm_compContinuousLinearMap_le
        (fun _ => L)
    _ ≤ _ := mul_le_mul_of_nonneg_right (B.bound j m hm (L w)) (pow_nonneg (norm_nonneg _) _)

end QG.Scalar.Integration.RegisteredClockBlocks
