import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction

/-! Left invariance of the normalized spatial average on original Fock space. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private Rotation rotationHaar rotationCompact from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_rotation_integrable from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry

/-- The normalized Haar average commutes with the actual spatial
rotation representation on the full Fock Hilbert space. -/
theorem wickVertexDyadic_physicalHaar_commutes {H : Hilbert} (S : Sectors H)
    (T : Op H) (a : Rotation) (v : H.E) :
    let V := wickVertexDyadic_physicalRotation S
    let A := wickVertexDyadic_rotationAverage V (wickVertexDyadic_physicalRotation_continuous S)
      (wickVertexDyadic_physicalRotation_inv_continuous S) T
    V a (A v) = A (V a v) := by
  intro V A
  let L := ((V a).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
  let f := wickVertexDyadic_rotationOrbit V T v
  let g := wickVertexDyadic_rotationOrbit V T (V a v)
  have hf : Integrable f rotationHaar :=
    wickVertexDyadic_rotation_integrable V (wickVertexDyadic_physicalRotation_continuous S)
      (wickVertexDyadic_physicalRotation_inv_continuous S) T v
  have hg : Integrable g rotationHaar :=
    wickVertexDyadic_rotation_integrable V (wickVertexDyadic_physicalRotation_continuous S)
      (wickVertexDyadic_physicalRotation_inv_continuous S) T (V a v)
  have hOrbit : (fun b => L (f b)) = fun b => g (a*b) := by
    funext b
    have hInner : (V (a*b)).symm (V a v) = (V b).symm v := by
      apply (V (a*b)).injective
      rw [(V (a*b)).apply_symm_apply, ← wickVertexDyadic_physicalRotation_mul,
        (V b).apply_symm_apply]
    change V a (V b (T ((V b).symm v))) = V (a*b) (T ((V (a*b)).symm (V a v)))
    rw [wickVertexDyadic_physicalRotation_mul, hInner]
  have hMap : rotationHaar.map (fun b : Rotation => a*b) = rotationHaar :=
    map_mul_left_eq_self (haarMeasure rotationCompact) a
  have hMeas : Measurable (fun b : Rotation => a*b) :=
    (continuous_const.mul continuous_id).measurable
  change L (∫ b, f b ∂rotationHaar) = ∫ b, g b ∂rotationHaar
  rw [← L.integral_comp_comm hf, hOrbit,
    ← integral_map hMeas.aemeasurable (hMap.symm ▸ hg.aestronglyMeasurable), hMap]

end QG.Scalar.Fields
