import QG.Geometry.Constraints.ConnectionRotation

/-! Spatial similarities on transverse-traceless Schwartz labels. -/

noncomputable section

open Matrix

namespace QG.Geometry.SpatialSimilarity
open ScalarModel

variable (T : SpatialSimilarity)

/-- Divergence transforms as a vector and gains the inverse length from differentiation. -/
theorem div_metric {P : Metric3} (hP : MatSmooth 1 P) (i : Axis) (x : Space3) :
    (∑ k, entryD (T.metric P) k i k x) =
      T.length⁻¹ * T.vec (fun j => ∑ k, entryD P k j k (T.point x)) i := by
  simp only [T.entry_metric hP, ← Finset.mul_sum, T.trace_connection_middle]
  rfl

private def actTest : Test →ₗ[ℝ] Test :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ T.linear ∘L shiftTest T.offset).toLinearMap

private theorem actTest_apply (f : Test) (x : Space3) : T.actTest f x = f (T.point x) := by
  exact shiftTest_apply T.offset f (T.linear x)

private def testMetric (q : TensorTest) : Metric3 := fun x => Matrix.of fun i j => q i j x

private def actTensor : TensorTest →ₗ[ℝ] TensorTest :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    ∑ a : Axis, ∑ b : Axis, (T.R i a * T.R j b) •
      (T.actTest ∘ₗ LinearMap.proj b ∘ₗ (LinearMap.proj a : TensorTest →ₗ[ℝ] (Axis → Test)))

private theorem actTensor_apply (q : TensorTest) (i j : Axis) (x : Space3) :
    T.actTensor q i j x = T.metric (testMetric q) x i j := by
  simp only [actTensor, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, _root_.sum_apply, _root_.smul_apply,
    T.actTest_apply, smul_eq_mul, metric, matrix_entries, testMetric, Matrix.of_apply]

private theorem actTensor_preserves (q : TensorTest)
    (hq : (∀ i j, q i j = q j i) ∧ (∀ x, ∑ i, q i i x = 0) ∧
      ∀ j x, ∑ i, partialD (q i j) i x = 0) :
    (∀ i j, T.actTensor q i j = T.actTensor q j i) ∧
      (∀ x, ∑ i, T.actTensor q i i x = 0) ∧
      ∀ j x, ∑ i, partialD (T.actTensor q i j) i x = 0 := by
  have hsym (y : Space3) : (testMetric q y)ᵀ = testMetric q y := by
    ext i j
    simp only [Matrix.transpose_apply, testMetric, Matrix.of_apply, hq.1 j i]
  have hsym' (i j : Axis) : T.actTensor q i j = T.actTensor q j i := by
    ext x
    rw [T.actTensor_apply, T.actTensor_apply]
    have h := (T.mat_transpose (testMetric q (T.point x))).trans
      (congrArg T.mat (hsym (T.point x)))
    exact congrArg (fun A : Mat3 => A j i) h
  refine ⟨hsym', ?_, ?_⟩
  · intro x
    simp only [T.actTensor_apply]
    change (T.mat (testMetric q (T.point x))).trace = 0
    rw [T.mat_trace]
    exact hq.2.1 (T.point x)
  · intro j x
    have hP : MatSmooth 1 (testMetric q) := fun a b => (q a b).smooth 1
    have hdiv : (fun b => ∑ k, entryD (testMetric q) k b k (T.point x)) = 0 := by
      funext b
      calc
        _ = ∑ k, partialD (q k b) k (T.point x) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          change partialD (q b k) k (T.point x) = _
          rw [hq.1 b k]
        _ = _ := hq.2.2 b (T.point x)
    calc
      _ = ∑ k, entryD (T.metric (testMetric q)) k j k x := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsym' k j]
        exact congrArg (fun f : Function3 => partialD f k x) (funext (T.actTensor_apply q j k))
      _ = _ := by rw [T.div_metric hP, hdiv, vec, Matrix.mulVec_zero, Pi.zero_apply, mul_zero]

private def actTT : TT →ₗ[ℝ] TT :=
  (T.actTensor ∘ₗ transverseTraceless.subtype).codRestrict transverseTraceless fun q => by
    have h : transverseTraceless.map T.actTensor ≤ transverseTraceless := by
      rw [transverseTraceless, Submodule.map_span_le]
      exact fun v hv => Submodule.subset_span (T.actTensor_preserves v hv)
    exact h ⟨q.val, q.property, rfl⟩

/-- Pull back Schwartz labels, rotating tensor indices and scaling momenta. -/
def act : Label →ₗ[ℝ] Label :=
  let actSlice := T.actTT.prodMap T.actTest
  actSlice.prodMap (T.length⁻¹ • actSlice)

theorem fields_act (z : Label) : fields (T.act z) = T.data (fields z) := by
  have hq : (fun i j x => T.actTensor z.1.1.val i j x) = (T.data (fields z)).q := by
    funext i j x
    exact T.actTensor_apply z.1.1.val i j x
  have hφ : (fun x => T.actTest z.1.2 x) = (T.data (fields z)).phi :=
    funext (T.actTest_apply z.1.2)
  have hp : (fun i j x => T.length⁻¹ * T.actTensor z.2.1.val i j x) =
      (T.data (fields z)).p := by
    funext i j x
    rw [T.actTensor_apply]
    rfl
  have hπ : (fun x => T.length⁻¹ * T.actTest z.2.2 x) = (T.data (fields z)).pi := by
    funext x
    rw [T.actTest_apply]
    rfl
  change Fields.mk _ _ _ _ = Fields.mk (T.data (fields z)).q (T.data (fields z)).phi
    (T.data (fields z)).p (T.data (fields z)).pi
  rw [← hq, ← hφ, ← hp, ← hπ]
  simp only [act, LinearMap.prodMap_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
    actTT, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    Submodule.coe_smul, Pi.smul_apply, FunLike.coe_smul]
  rfl

end QG.Geometry.SpatialSimilarity
