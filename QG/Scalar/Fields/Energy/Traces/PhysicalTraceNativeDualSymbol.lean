import QG.Scalar.Fields.Energy.Traces.PhysicalTraceOneParticleMesh
import QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrectionLocalSymbol
import Mathlib.Analysis.Normed.Operator.Extend

/-! The complementary derivative in the square-root frequency coordinate. -/

noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap

set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1800000

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule)
open QG.Scalar.Geometry.PhysicalCorrectionLabelProduct
open private correctionRiesz correctionRiesz_norm correctionLabel_real_inner from
  QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrectionLocalSymbol
open private regularEnergyRepresent regularEnergyRepresent_inner from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularShift

variable {s : Schedule} {j : ℕ}

/-- The closed upper-band carrier for the energy dual. -/
abbrev PhysicalTraceEnergyClosure (b : ℝ) :=
  (SignedFreeNativeEnergy b).topologicalClosure

instance (b : ℝ) : CompleteSpace (PhysicalTraceEnergyClosure b) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def physicalTraceEnergyInclude (b : ℝ) :
    SignedFreeNativeEnergy b →ₗ[ℝ] PhysicalTraceEnergyClosure b :=
  Submodule.inclusion (Submodule.le_topologicalClosure _)

private theorem physicalTrace_energyInclude_dense (b : ℝ) :
    DenseRange (physicalTraceEnergyInclude b) :=
  (denseRange_inclusion_iff (Submodule.le_topologicalClosure (SignedFreeNativeEnergy b))).mpr
    (fun _ h => h)

private def nativeDualFunctional (S : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (z : SignedFreeNativeEnergy (s.band j)) :
    SignedFreeNativeEnergy (s.band j) →L[ℝ] ℝ :=
  (fderiv ℝ U z).comp
    (physicalTrace_translateNativeEnergy (s.band j) 0 - physicalTrace_installedMeshEnergy S hb 0)

/-- The one-label symbol with the square-root frequency already assigned
to removal. The real Riesz representative is taken in the original
native energy coordinate. -/
def physicalTraceNativeDualSymbol (S : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (z : SignedFreeNativeEnergy (s.band j)) :
    PhysicalTraceEnergyClosure (s.band j) :=
  (2 : ℝ)⁻¹ • correctionRiesz ((nativeDualFunctional S hb U z).toLinearMap.extendOfNorm
    (physicalTraceEnergyInclude (s.band j)))

theorem physicalTrace_nativeDualSymbol_norm (S : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (z : SignedFreeNativeEnergy (s.band j)) :
    ‖physicalTraceNativeDualSymbol S hb U z‖ ≤ (3 / 2 : ℝ) * ‖fderiv ℝ U z‖ := by
  rw [physicalTraceNativeDualSymbol, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
    correctionRiesz_norm]
  have h : ‖physicalTrace_translateNativeEnergy (s.band j) 0 -
      physicalTrace_installedMeshEnergy S hb 0‖ ≤ 3 := by
    refine (norm_sub_le (physicalTrace_translateNativeEnergy (s.band j) 0)
      (physicalTrace_installedMeshEnergy S hb 0)).trans ?_
    linarith only [physicalTrace_translateNativeEnergy_norm (s.band j) 0,
      physicalTrace_installedMeshEnergy_norm S hb 0]
  have hn : ‖nativeDualFunctional S hb U z‖ ≤ 3 * ‖fderiv ℝ U z‖ :=
    (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (mul_comm _ _))
  calc
    _ ≤ (2 : ℝ)⁻¹ * (3 * ‖fderiv ℝ U z‖) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply LinearMap.opNorm_extendOfNorm_le (physicalTrace_energyInclude_dense _) (by positivity)
      exact fun w => (le_opNorm (nativeDualFunctional S hb U z) w).trans
        (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    _ = _ := by ring

theorem physicalTrace_nativeDualSymbol_pair (S : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (z w : SignedFreeNativeEnergy (s.band j)) :
    2 * ⟪physicalTraceNativeDualSymbol S hb U z, physicalTraceEnergyInclude _ w⟫_ℝ =
      fderiv ℝ U z ((physicalTrace_translateNativeEnergy (s.band j) 0 -
        physicalTrace_installedMeshEnergy S hb 0) w) := by
  rw [physicalTraceNativeDualSymbol]
  rw [real_inner_smul_left
    (correctionRiesz ((nativeDualFunctional S hb U z).toLinearMap.extendOfNorm
      (physicalTraceEnergyInclude (s.band j)))) (physicalTraceEnergyInclude _ w) (2 : ℝ)⁻¹]
  rw [show correctionRiesz ((nativeDualFunctional S hb U z).toLinearMap.extendOfNorm
      (physicalTraceEnergyInclude (s.band j))) = regularEnergyRepresent _ from rfl,
    regularEnergyRepresent_inner]
  rw [LinearMap.extendOfNorm_eq (physicalTrace_energyInclude_dense _)
    ⟨‖nativeDualFunctional S hb U z‖, le_opNorm (nativeDualFunctional S hb U z)⟩ w]
  change 2 * ((2 : ℝ)⁻¹ * nativeDualFunctional S hb U z w) = _
  rw [nativeDualFunctional, ContinuousLinearMap.comp_apply]
  ring

/-- In the exact full first-order symbol, an arbitrary uncompressed
one-particle direction enters through the original weighted removal read. -/
theorem physicalTrace_nativeDualSymbol_localJet (S : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (v : OneParticleLabel) :
    let W := physicalTraceOneParticleEnergy (s.band j) (by linarith)
    let T := QG.Scalar.Geometry.nativeRadialScalarStage S
    let z := W (physicalTraceMeshSynthesis T hb (physicalTraceMeshCoordinates T hb v))
    regularEnergyCorrectionLocalJet U (physicalTrace_installedMeshEnergy S hb 0)
      (physicalTrace_translateNativeEnergy (s.band j) 0) (W v) =
        U z + 2 * ⟪physicalTraceNativeDualSymbol S hb U z, physicalTraceEnergyInclude _ (W v)⟫_ℝ := by
  intro W T z
  have hMesh : z = physicalTrace_installedMeshEnergy S hb 0 (W v) :=
    DFunLike.congr_fun (physicalTrace_mesh_intertwines S hb) v
  rw [hMesh, physicalTrace_nativeDualSymbol_pair]
  rfl

end QG.Scalar.Fields
