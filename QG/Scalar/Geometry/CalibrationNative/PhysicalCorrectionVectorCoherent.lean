import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionLabelProduct
import QG.Scalar.Geometry.CalibrationNative.PhysicalAntiWickDisplacement

/-! The vector coherent operator on the physical removal carrier. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionVectorCoherent
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields
open NativeAntiWickCoherent PhysicalCorrectionCappedRemoval PhysicalCorrectionLabelProduct

variable {H : Hilbert} (S : Sectors H) (P : DS.Modes)

/-- The coherent projection acts on the spectator Fock factor. The
symbol supplies the actual one-particle wave in the other factor. -/
def column (g : MeshSpace P → OneParticleLabel) (v : H.E) (z : MeshSpace P) : RemovalSpace :=
  insertLabel S (g z) (regularCoherentProjection S P z v)

private theorem column_integrable {g : MeshSpace P → OneParticleLabel} (hg : Integrable g) (v : H.E) :
    Integrable (column S P g v) := by
  apply (hg.norm.mul_const ‖v‖).mono'
  · exact (insertLabel S).continuous₂.comp_aestronglyMeasurable₂
      hg.aestronglyMeasurable (regularCoherentProjection_continuous S P v).aestronglyMeasurable
  · exact Eventually.of_forall fun z => by
      simp only [column, insertLabel_apply, pure_norm]
      exact mul_le_mul_of_nonneg_left (regularCoherentProjection_norm_apply S P z v)
        (norm_nonneg _)

private def vectorIntegralLinear (g : MeshSpace P → OneParticleLabel) (hg : Integrable g) :
    H.E →ₗ[ℂ] RemovalSpace where
  toFun v := ∫ z, column S P g v z
  map_add' v w := by
    rw [← integral_add (column_integrable S P hg v) (column_integrable S P hg w)]
    simp only [column, map_add]
  map_smul' c v := by
    change (∫ z, column S P g (c • v) z) = c • ∫ z, column S P g v z
    rw [← integral_smul]
    simp only [column, map_smul]

/-- Physical vector Toeplitz quantization with the exact coefficient
Lebesgue normalization. The output carries a separate one-particle label. -/
def vectorIntegral (g : MeshSpace P → OneParticleLabel) (hg : Integrable g) :
    H.E →L[ℂ] RemovalSpace :=
  ((Real.pi ^ P.d)⁻¹ : ℝ) • (vectorIntegralLinear S P g hg).mkContinuous
    (∫ z, ‖g z‖) fun v => by
      change ‖∫ z, column S P g v z‖ ≤ _
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      apply integral_mono (column_integrable S P hg v).norm (hg.norm.mul_const ‖v‖)
      intro z
      simp only [column, insertLabel_apply, pure_norm]
      exact mul_le_mul_of_nonneg_left (regularCoherentProjection_norm_apply S P z v)
        (norm_nonneg _)

theorem vectorIntegral_apply {g : MeshSpace P → OneParticleLabel} (hg : Integrable g) (v : H.E) :
    vectorIntegral S P g hg v = ((Real.pi ^ P.d)⁻¹ : ℝ) • ∫ z, column S P g v z := rfl

theorem vectorIntegral_norm_le_l1 {g : MeshSpace P → OneParticleLabel} (hg : Integrable g) :
    ‖vectorIntegral S P g hg‖ ≤ (Real.pi ^ P.d)⁻¹ * ∫ z, ‖g z‖ := by
  rw [vectorIntegral, norm_smul, Real.norm_of_nonneg (by positivity :
    0 ≤ (Real.pi ^ P.d)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply LinearMap.mkContinuous_norm_le
  exact integral_nonneg fun _ => norm_nonneg _

theorem vectorIntegral_entry {g : MeshSpace P → OneParticleLabel} (hg : Integrable g)
    (t : RemovalSpace) (v : H.E) :
    ⟪t, vectorIntegral S P g hg v⟫_ℂ =
      ((Real.pi ^ P.d)⁻¹ : ℝ) • ∫ z, ⟪t, column S P g v z⟫_ℂ := by
  rw [vectorIntegral_apply, inner_smul_right_eq_smul]
  congr 1
  exact (((innerSL ℂ t).restrictScalars ℝ).integral_comp_comm
    (column_integrable S P hg v)).symm

/-- Exact test against a physical product wave. The kernel is exactly
the existing scalar coherent projection and includes all spectators. -/
theorem vectorIntegral_product_entry {g : MeshSpace P → OneParticleLabel} (hg : Integrable g)
    (x : OneParticleLabel) (u v : H.E) :
    ⟪pure S x u, vectorIntegral S P g hg v⟫_ℂ =
      ((Real.pi ^ P.d)⁻¹ : ℝ) •
        ∫ z, ⟪x, g z⟫_ℂ * ⟪u, regularCoherentProjection S P z v⟫_ℂ := by
  rw [vectorIntegral_entry S P hg]
  simp only [column, insertLabel_apply, pure_inner]

end QG.Scalar.Geometry.PhysicalCorrectionVectorCoherent
