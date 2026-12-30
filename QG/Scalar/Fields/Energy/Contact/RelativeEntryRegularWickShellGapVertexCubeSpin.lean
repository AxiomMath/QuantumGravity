import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeMode

/-! Pointwise orthonormality of the scalar and tensor cube polarizations. -/

noncomputable section

open Set Metric
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Canonical.PolygonView (unit cross)

open private frameProperties frameTensor_mass inner_components
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPolarization

private theorem wickVertexCubeFrame_cross_mass (u v : Space3)
    (hu : ‖u‖ ^ 2 = 1) (hv : ‖v‖ ^ 2 = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    (∑ ij : Axis × Axis, ((u ij.1 * v ij.2 + v ij.1 * u ij.2) / Real.sqrt 2) ^ 2) = 1 := by
  calc
    _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 + ⟪u, v⟫_ℝ ^ 2 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, div_pow,
        Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), EuclideanSpace.real_norm_sq_eq, inner_components]
      ring
    _ = _ := by rw [hu, hv, huv]; norm_num

private theorem wickVertexCubeFrame_cross_plus (u v : Space3)
    (huv : ⟪u, v⟫_ℝ = 0) :
    (∑ ij : Axis × Axis, ((u ij.1 * u ij.2 - v ij.1 * v ij.2) / Real.sqrt 2) *
      ((u ij.1 * v ij.2 + v ij.1 * u ij.2) / Real.sqrt 2)) = 0 := by
  calc
    _ = (‖u‖ ^ 2 - ‖v‖ ^ 2) * ⟪u, v⟫_ℝ := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq,
        inner_components]
      have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      simp only [div_mul_div_comm, h]
      ring
    _ = _ := by rw [huv, mul_zero]

private theorem wickVertexCubeFrame_pair (w : Space3) {k : Space3}
    (hk : k ≠ 0) (hw : wickVertexFramePole w k ≠ 0) (b b' : Bool) :
    (∑ ij : Axis × Axis, wickVertexFrameEntry w b ij k * wickVertexFrameEntry w b' ij k) =
      if b = b' then 1 else 0 := by
  let u := unit (wickVertexFramePole w k)
  let v := cross (unit k) u
  obtain ⟨hu, hv, huv, _, _⟩ := frameProperties (w := w) hk hw
  cases b <;> cases b' <;> simp only [wickVertexFrameEntry, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte]
  · simpa only [pow_two] using frameTensor_mass u v hu hv huv
  · exact wickVertexCubeFrame_cross_plus u v huv
  · simpa only [mul_comm] using wickVertexCubeFrame_cross_plus u v huv
  · simpa only [pow_two] using wickVertexCubeFrame_cross_mass u v hu hv huv

/-- On the patch plateau the three physical polarizations are pointwise
orthonormal in the scalar and tensor component sum. -/
theorem wickVertexCubePatchFibre_pair (P : WickVertexFramePatch) {k : Space3}
    (hk : k ∈ closedBall P.center P.bump.rIn) (b b' : Option Bool) :
    (∑ a : Component, conj (wickVertexCubePatchFibre P b k a) *
      wickVertexCubePatchFibre P b' k a) = if b = b' then 1 else 0 := by
  obtain ⟨hn, hp⟩ := P.transverse k (closedBall_subset_closedBall P.bump.rIn_lt_rOut.le hk)
  have hP := P.bump.one_of_mem_closedBall hk
  cases b <;> cases b' <;> simp [wickVertexCubePatchFibre, Fintype.sum_sum_type,
    WickVertexFramePatch.entry, hP, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rename_i b b'
  simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using
    congrArg Complex.ofReal (wickVertexCubeFrame_pair P.pole hn hp b b')

end QG.Scalar.Fields
