import QG.Scalar.Fields.Energy.Traces.PhysicalTraceDualDilation

/-! Continuity and exterior zero germ of the native energy-dual free leg. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule)
open NativeAntiWickCoherent (MeshSpace label)
open private correctionRiesz from QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrectionLocalSymbol
open private physicalTrace_energyInclude_dense nativeDualFunctional from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeDualSymbol
open private meshBandSynthesis meshBandSynthesis_adjoint from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceOneParticleMesh
open private CorrectionBand physicalTrace_bandLabel from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceOneParticleBand
open QG.Scalar.Geometry.PhysicalCorrectionLabelProduct (OneParticleLabel)

set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1900000

private def extendEnergyDual (b : ℝ) :
    (SignedFreeNativeEnergy b →L[ℝ] ℝ) →L[ℝ] (PhysicalTraceEnergyClosure b →L[ℝ] ℝ) := by
  let E := SignedFreeNativeEnergy b
  let I := physicalTraceEnergyInclude b
  let ext₀ (f : E →L[ℝ] ℝ) := f.toLinearMap.extendOfNorm I
  have hRead (f : E →L[ℝ] ℝ) (v : E) : ext₀ f (I v) = f v :=
    LinearMap.extendOfNorm_eq (physicalTrace_energyInclude_dense b) ⟨‖f‖, f.le_opNorm⟩ v
  let A : (E →L[ℝ] ℝ) →ₗ[ℝ] (PhysicalTraceEnergyClosure b →L[ℝ] ℝ) :=
    { toFun := ext₀
      map_add' f g := by
        refine LinearMap.extendOfNorm_unique (physicalTrace_energyInclude_dense b) ‖f+g‖
          (f+g).le_opNorm (ext₀ f + ext₀ g) ?_
        ext1 v
        change ext₀ f (I v) + ext₀ g (I v) = f v + g v
        rw [hRead, hRead]
      map_smul' a f := by
        refine LinearMap.extendOfNorm_unique (physicalTrace_energyInclude_dense b) ‖a • f‖
          (a • f).le_opNorm (a • ext₀ f) ?_
        ext1 v
        change a • ext₀ f (I v) = a • f v
        rw [hRead] }
  have hBound (f : E →L[ℝ] ℝ) : ‖A f‖ ≤ ‖f‖ :=
    LinearMap.opNorm_extendOfNorm_le (physicalTrace_energyInclude_dense b) (norm_nonneg f) f.le_opNorm
  have hLips : LipschitzWith 1 A := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    have hSub : A (f - g) = A f - A g := by
      refine LinearMap.extendOfNorm_unique (physicalTrace_energyInclude_dense b) ‖f-g‖
        (f-g).le_opNorm (ext₀ f - ext₀ g) ?_
      ext1 v
      change ext₀ f (I v) - ext₀ g (I v) = f v - g v
      rw [hRead, hRead]
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hSub]
    exact hBound (f - g)
  exact ⟨A, hLips.continuous⟩

variable {s : Schedule} {j : ℕ}

theorem physicalTrace_nativeDualSymbol_continuous (S : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (hU : ContDiff ℝ 1 U) :
    Continuous (physicalTraceNativeDualSymbol S hb U) := by
  unfold physicalTraceNativeDualSymbol
  change Continuous (fun z =>
    (2 : ℝ)⁻¹ • correctionRiesz (extendEnergyDual (s.band j) (nativeDualFunctional S hb U z)))
  apply (continuous_const (y := (2 : ℝ)⁻¹)).smul
  apply correctionRiesz.continuous.comp
  apply (extendEnergyDual _).continuous.comp
  exact (ContinuousLinearMap.compL ℝ (SignedFreeNativeEnergy (s.band j))
    (SignedFreeNativeEnergy (s.band j)) ℝ).continuous₂.comp
    ((hU.continuous_fderiv (by decide)).prodMk continuous_const)

theorem physicalTrace_nativeDualSymbol_of_fderiv_zero (S : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (z : SignedFreeNativeEnergy (s.band j))
    (h : fderiv ℝ U z = 0) : physicalTraceNativeDualSymbol S hb U z = 0 := by
  apply norm_eq_zero.mp
  have hBound := physicalTrace_nativeDualSymbol_norm S hb U z
  rw [h] at hBound
  rw [norm_zero (E := SignedFreeNativeEnergy (s.band j) →L[ℝ] ℝ), mul_zero] at hBound
  exact le_antisymm hBound (norm_nonneg _)

/-- Exact orthogonal coordinate read before the stage Gram matrix. -/
theorem physicalTrace_meshCoordinates_read (S : Stage s j) (hb : 2 ≤ s.band j)
    (v : CorrectionBand (s.band j)) :
    physicalTraceMeshCoordinates S hb (physicalTraceOneParticleInclusion (s.band j) v) =
      label S.modes (frameRep (v : RealFrameAmbient)) := by
  let i := physicalTraceOneParticleInclusion (s.band j)
  change (meshBandSynthesis S hb).adjoint (i.adjoint (i v)) = _
  rw [show i.adjoint (i v) = v from
    DFunLike.congr_fun (physicalTrace_bandLabel (s.band j)).adjoint_comp_self v,
    meshBandSynthesis_adjoint]

end QG.Scalar.Fields
