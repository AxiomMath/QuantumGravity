import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshDual

/-! The translated native projection in the full deterministic energy norm. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
  NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol
open ScalarModel.BH (Schedule units)
open Dirichlet (xNorm_zero_eq_normAmp)
open private nativeCollar_xWeight_zero from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy
open private energy_translate from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy
open private pair_toAmp_left from QG.Scalar.Geometry.Flow.ReadingFirst
open private amplitude_translated normAmp_translate_exact
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

variable {s : Schedule} {j : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Use the physical full free-energy representative as an element of
Lebesgue L². Only its almost-everywhere class enters the embedding. -/
def physicalTrace_energyEmbedding (rep : E → Amp)
    (hEnergy : ∀ z, Amplitude (toEnergy units (rep z)))
    (hNorm : ∀ z, normAmp (toEnergy units (rep z)) ≤ ‖z‖)
    (hAdd : ∀ u v, rep (u + v) =ᵐ[volume] rep u + rep v)
    (hSmul : ∀ (r : ℝ) u, rep (r • u) =ᵐ[volume] (r : ℂ) • rep u) :
    E →L[ℝ] RealFrameAmbient := by
  let A : E →ₗ[ℝ] RealFrameAmbient :=
    { toFun := fun z => ampLp (toEnergy units (rep z))
      map_add' := fun u v => by
        rw [← ampLp_add (hEnergy u) (hEnergy v)]
        apply ampLp_congr (hEnergy (u + v)) (amplitude_add (hEnergy u) (hEnergy v))
        filter_upwards [hAdd u v] with k hk
        simp only [toEnergy, weightedAmp, hk, Pi.add_apply, smul_add]
      map_smul' := fun r z => by
        change ampLp (toEnergy units (rep (r • z))) = (r : ℂ) • ampLp (toEnergy units (rep z))
        rw [← ampLp_smul _ (hEnergy z)]
        apply ampLp_congr (hEnergy (r • z)) (amplitude_smul _ (hEnergy z))
        filter_upwards [hSmul r z] with k hk
        simp only [toEnergy, weightedAmp, hk, Pi.smul_apply, smul_comm (Real.sqrt _)] }
  exact A.mkContinuous 1 (fun z => by
    change ‖ampLp (toEnergy units (rep z))‖ ≤ _
    rw [ampLp_norm (hEnergy z), one_mul]
    exact hNorm z)

variable (rep : E → Amp)
  (hEnergy : ∀ z, Amplitude (toEnergy units (rep z)))
  (hNorm : ∀ z, normAmp (toEnergy units (rep z)) ≤ ‖z‖)
  (hAdd : ∀ u v, rep (u + v) =ᵐ[volume] rep u + rep v)
  (hSmul : ∀ (r : ℝ) u, rep (r • u) =ᵐ[volume] (r : ℂ) • rep u)

/-- The same native matrix and synthesis as in the white chart, with
the reciprocal weight applied to the original mesh tests. -/
def physicalTrace_energyMap (S : Stage s j) (y : Space3) :
    E →L[ℝ] NativeCollarEnergySpace S :=
  ((physicalTrace_meshRead S (toAmp units ∘ S.modes.b) y).restrictScalars ℝ).comp
    (physicalTrace_energyEmbedding rep hEnergy hNorm hAdd hSmul)

theorem physicalTrace_energyMap_apply (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    (y : Space3) (z : E) :
    physicalTrace_energyMap rep hEnergy hNorm hAdd hSmul S y z =
      nativeCollarProjectedLabel S (DS.translate y (rep z)) := by
  change physicalTrace_meshRead S (fun i => toAmp units (S.modes.b i)) y
    (ampLp (toEnergy units (rep z))) = _
  rw [physicalTrace_meshRead_apply S _ (physicalTrace_projectedMode_dual_valid S hModes) y (hEnergy z)]
  have hPair (i : Fin S.modes.d) :
      pairAmp (toAmp units (S.modes.b i)) (DS.translate y (toEnergy units (rep z))) =
        pairAmp (S.modes.b i) (DS.translate y (rep z)) := by
    rw [← energy_translate, pair_toAmp_left]
    exact realFrame_pair_congr EventuallyEq.rfl (toAmp_toEnergy units _)
  simp only [hPair]
  rfl

theorem physicalTrace_energyMap_continuous (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes) :
    Continuous (physicalTrace_energyMap rep hEnergy hNorm hAdd hSmul S) := by
  exact ((restrictScalarsL ℂ RealFrameAmbient (NativeCollarEnergySpace S) ℝ ℝ).continuous.comp
    (physicalTrace_meshRead_continuous S _ (physicalTrace_projectedMode_dual_valid S hModes))).clm_comp
    continuous_const

theorem physicalTrace_energyMap_measurable (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes) :
    AEStronglyMeasurable (physicalTrace_energyMap rep hEnergy hNorm hAdd hSmul S) volume :=
  (physicalTrace_energyMap_continuous rep hEnergy hNorm hAdd hSmul S hModes).comp_aestronglyMeasurable
    aestronglyMeasurable_id

/-- The original native two-octave mesh has energy operator price two.
The bound is uniform in space, input, stage, rank and both band edges. -/
theorem physicalTrace_energyMap_norm_le (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    (hProject : S.project = nativeRadialPhysicalProject s j)
    (hRep : ∀ z, Amplitude (rep z)) (y : Space3) :
    ‖physicalTrace_energyMap rep hEnergy hNorm hAdd hSmul S y‖ ≤ 2 := by
  apply opNorm_le_bound _ (by norm_num) (fun z => ?_)
  rw [physicalTrace_energyMap_apply rep hEnergy hNorm hAdd hSmul S hModes,
    nativeCollarProjectedLabel, nativeCollarEnergyCoordinates_norm]
  have hValid : X 0 (toEnergy units (DS.translate y (rep z))) := by
    rw [energy_translate]
    simpa only [X, nativeCollar_xWeight_zero] using amplitude_translated (hEnergy z) y
  have h := (nativeRadialPhysicalProject_toEnergy_le s j 0
    (amplitude_translated (hRep z) y) hValid).2
  rw [← hProject] at h
  change xNorm 0 (toEnergy units (S.project (DS.translate y (rep z)))) ≤ _
  calc
    _ ≤ 2 * 4 ^ (0 : ℕ) * xNorm 0 (toEnergy units (DS.translate y (rep z))) := h
    _ = 2 * normAmp (toEnergy units (rep z)) := by
      rw [energy_translate, xNorm_zero_eq_normAmp, normAmp_translate_exact, pow_zero, mul_one]
    _ ≤ 2 * ‖z‖ := mul_le_mul_of_nonneg_left (hNorm z) (by norm_num)

end QG.Scalar.Fields
