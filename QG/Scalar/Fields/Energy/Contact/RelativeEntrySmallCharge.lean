import QG.ScalarModel.Amplitudes
import QG.Spectral.Forms

/-! The scalar charge comparison after the particle-frame graph estimate. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

private theorem rawMean_of_vacuum_subtracted_graph {H : Hilbert} (A : Spectrum H)
    {o v e : H.E} (ho : Graph A.operator o 0) (h : Graph A.operator (v-o) e) :
    rawMean A v = (⟪v-o,e⟫_ℂ).re := by
  have hv : Graph A.operator v e := by
    simpa only [sub_add_cancel, add_zero] using
      graphMem.mpr (A.operator.graph.add_mem (graphMem.mp h) (graphMem.mp ho))
  have hz : ⟪o,e⟫_ℂ = 0 := by
    rw [← symmetricPair (realSymmetric A (f := id) measurable_id) ho hv,
      inner_zero_left]
  change (∫ t, t ∂A.law v) = _
  rw [← operatorPair hv, inner_sub_left, hz, sub_zero]

/-- Both slots of the fitted-energy difference can use the
    vacuum-subtracted vector. The applied operator defect is pulled back
    through the exact fitting unitary. -/
theorem relativeEntry_fitted_charge_of_subtracted_graph {H : Hilbert}
    (A : Spectrum H) (hA : A.nonnegative) (U : Unitary H H)
    {o v e f : H.E} (ho : Graph A.operator o 0) (hFix : U o = o)
    (he : Graph A.operator (v-o) e) (hf : Graph A.operator (U (v-o)) f) :
    U v ∈ A.root.domain ∧
      |rawMean A (U v) - rawMean A v| ≤ ‖v-o‖ * ‖U.symm f - e‖ := by
  have hsub : U (v-o) = U v - o := by rw [map_sub, hFix]
  rw [hsub] at hf
  have hF : Graph A.operator (U v) f := by
    simpa only [sub_add_cancel, add_zero] using
      graphMem.mpr (A.operator.graph.add_mem (graphMem.mp hf) (graphMem.mp ho))
  refine ⟨operatorToRoot hA hF.choose, ?_⟩
  rw [rawMean_of_vacuum_subtracted_graph A ho hf, rawMean_of_vacuum_subtracted_graph A ho he,
    ← Complex.sub_re, ← hsub, ← LinearIsometryEquiv.apply_symm_apply U f,
    U.inner_map_map, ← inner_sub_right]
  simp only [LinearIsometryEquiv.symm_apply_apply]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

end QG.Scalar.Fields
