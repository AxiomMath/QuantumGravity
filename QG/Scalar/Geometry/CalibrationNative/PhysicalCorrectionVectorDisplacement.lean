import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionVectorCoherent

/-! Displacement transports the spectator factor of the labelled integral. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionVectorDisplacement
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields
open NativeAntiWickCoherent PhysicalNumberOrbitGraph PhysicalAntiWickDisplacement
open PhysicalCorrectionCappedRemoval PhysicalCorrectionLabelProduct PhysicalCorrectionVectorCoherent

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (P : DS.Modes)

theorem coherent_projection_displacement_entry {f : Amp} (hf : Amplitude f)
    (z : MeshSpace P) (u v : H.E) :
    let S := NativeAntiWickOperator.sectors F
    ⟪F.D f u, regularCoherentProjection S P z (F.D f v)⟫_ℂ =
      ⟪u, regularCoherentProjection S P (z - label P f) v⟫_ℂ := by
  intro S
  let D := F.D f
  let E := regularCoherentProjection S P z
  have hEq : conjugate D.symm E = regularCoherentProjection S P (z - label P f) := by
    apply operatorDiag
    intro w
    change ⟪w, D.symm (E (D w))⟫_ℂ = _
    rw [← D.inner_map_map w (D.symm (E (D w))), D.apply_symm_apply]
    exact coherent_projection_displacement_diagonal F P hf z w
  rw [← hEq]
  change _ = ⟪u, D.symm (E (D v))⟫_ℂ
  rw [← D.inner_map_map u (D.symm (E (D v))), D.apply_symm_apply]

private theorem shift_integrable {g : MeshSpace P → OneParticleLabel} (hg : Integrable g)
    (a : MeshSpace P) : Integrable (fun z => g (z + a)) :=
  (measurePreserving_add_right volume a).integrable_comp_of_integrable hg

/-- The transported vector quantization translates the mesh symbol by
the projected Weyl displacement and acts as identity on the removed label. -/
theorem vectorIntegral_displacement_entry {g : MeshSpace P → OneParticleLabel}
    (hg : Integrable g) {f : Amp} (hf : Amplitude f) (x : OneParticleLabel) (u v : H.E) :
    let S := NativeAntiWickOperator.sectors F
    let gShift := fun z => g (z + label P f)
    ⟪pure S x (F.D f u), vectorIntegral S P g hg (F.D f v)⟫_ℂ =
      ⟪pure S x u, vectorIntegral S P gShift (shift_integrable P hg _) v⟫_ℂ := by
  intro S gShift
  rw [vectorIntegral_product_entry, vectorIntegral_product_entry]
  congr 1
  let k (z : MeshSpace P) :=
    ⟪x, g z⟫_ℂ * ⟪u, regularCoherentProjection S P (z - label P f) v⟫_ℂ
  calc
    _ = ∫ z, k z := integral_congr_ae (.of_forall fun z => by
      dsimp only [k]
      rw [coherent_projection_displacement_entry F P hf z u v])
    _ = ∫ z, k (z + label P f) := (integral_add_right_eq_self k _).symm
    _ = _ := by simp [k, gShift]

end QG.Scalar.Geometry.PhysicalCorrectionVectorDisplacement
