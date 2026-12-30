import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCopyGram

/-! The Gram of the original signed tensors on the polygon measure. -/

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private integral_eq_of_fixed_shape from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCopyGram

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

set_option autoImplicit false

/-- Replacing the shapes on one chart preserves the complex Gram of the signed tensors. -/
theorem tensor_gram {H : Hilbert} {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order} [IsProbabilityMeasure μ] {A : Chart s μ shape} {p : Packed s}
    (M N : Shapes A p) (d : Mesh s) (z z' : Slot) (e e' : PartnerFrame.Signs)
    (j j' : Fin p.n) (rev rev' : Bool) (F G : Mat3 × Space3 → H.E)
    {U V U' V' : Lp H.E 2 (polygonMeasure μ)}
    (hU : ⇑U =ᵐ[polygonMeasure μ] fun y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base =>
      EmissionSpace.signed M d z e j rev y.2.2.1 y.2.2.2 • F (y.1, y.2.1))
    (hV : ⇑V =ᵐ[polygonMeasure μ] fun y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base =>
      EmissionSpace.signed M d z' e' j' rev' y.2.2.1 y.2.2.2 • G (y.1, y.2.1))
    (hU' : ⇑U' =ᵐ[polygonMeasure μ] fun y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base =>
      EmissionSpace.signed N d z e j rev y.2.2.1 y.2.2.2 • F (y.1, y.2.1))
    (hV' : ⇑V' =ᵐ[polygonMeasure μ] fun y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base =>
      EmissionSpace.signed N d z' e' j' rev' y.2.2.1 y.2.2.2 • G (y.1, y.2.1)) :
    ⟪U, V⟫_ℂ = ⟪U', V'⟫_ℂ := by
  let integrand (T : Shapes A p) (y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base) :=
    ⟪EmissionSpace.signed T d z e j rev y.2.2.1 y.2.2.2 • F (y.1, y.2.1),
      EmissionSpace.signed T d z' e' j' rev' y.2.2.1 y.2.2.2 • G (y.1, y.2.1)⟫_ℂ
  have hM : (fun y => ⟪U y, V y⟫_ℂ) =ᵐ[polygonMeasure μ] integrand M := by
    filter_upwards [hU, hV] with y h₁ h₂
    exact congrArg₂ (inner ℂ) h₁ h₂
  have hN : (fun y => ⟪U' y, V' y⟫_ℂ) =ᵐ[polygonMeasure μ] integrand N := by
    filter_upwards [hU', hV'] with y h₁ h₂
    exact congrArg₂ (inner ℂ) h₁ h₂
  rw [L2.inner_def, L2.inner_def, integral_congr_ae hM, integral_congr_ae hN]
  apply integral_eq_of_fixed_shape ((L2.integrable_inner (𝕜 := ℂ) U V).congr hM)
    ((L2.integrable_inner (𝕜 := ℂ) U' V').congr hN)
  intro g k ζ
  simp only [integrand, inner_smul_left, inner_smul_right, ← mul_assoc, integral_mul_const]
  apply congrArg (· * ⟪F (g, k), G (g, k)⟫_ℂ)
  simpa only [mul_comm] using
    QG.Scalar.Microscopic.PhysicalPolygonCopyGram.signed_shape_gram M N d z z' e e' j j' rev rev' ζ

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
