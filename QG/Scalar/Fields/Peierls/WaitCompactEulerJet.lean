import QG.Scalar.Fields.Peierls.WaitAuxiliaryEulerBridge
import QG.Scalar.Fields.Peierls.WaitAuxiliaryChartProbe

/-! Pointwise homogeneous Euler jet against the actual auxiliary chart probe. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

/-- The auxiliary chart probe is differentiable along the actual strong
affine ray at each spatial point. -/
theorem sliceChartAuxiliaryProbe_differentiableAt (c : Constants) {y v : Amp}
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (a w : Auxiliary 2)
    (b : TestAux) (r : Space3) (i j : Index) :
    DifferentiableAt ℝ (fun s : ℝ => sliceChartMetricTangent c
      (coordinates 2 (y + s • v),a + s • w) (0,includeAux 2 b) r i j) 0 := by
  let B := Space3 →ᵇ ℝ
  let P : FieldInput := (0,includeAux 2 b)
  let E : (FieldInput →L[ℝ] B) →L[ℝ] ℝ := (BoundedContinuousFunction.evalCLM ℝ r).comp
    (ContinuousLinearMap.apply ℝ B P)
  let M (p : FieldInput) := fderiv ℝ (fun q => assembledSlice c q i j) p
  have hm : ContDiff ℝ 1 M := (assembledSlice_contDiff c i j).fderiv_right (by simp)
  have hr := candidateRay_coordinate_deriv (hy 2) (hv 2) a w
  change DifferentiableAt ℝ (fun s : ℝ => E (M (coordinates 2 (y + s • v),a + s • w))) 0
  exact E.differentiableAt.comp 0
    ((hm.differentiable one_ne_zero _).comp 0 hr.differentiableAt)

/-- When both the Euler expression and its derivative vanish at the
background, its actual compact pairing has zero pointwise first derivative. -/
theorem compactEulerPairDensity_hasDerivAt_zero (c : Constants)
    {g : ℝ → Metric4} {φ : ℝ → Function4} {W : ℝ → Source} {t : ℝ} {r : Space3}
    (hZero : fieldEq c (g 0) (φ 0) (t,r) = 0)
    (hD : HasDerivAt (fun s : ℝ => fieldEq c (g s) (φ s) (t,r)) 0 0)
    (hWM : ∀ i j, DifferentiableAt ℝ (fun s : ℝ => (W s).1 (t,r) i j) 0)
    (hWS : DifferentiableAt ℝ (fun s : ℝ => (W s).2 (t,r)) 0)
    (hρ : DifferentiableAt ℝ (fun s : ℝ => massElement (g s (t,r))) 0) :
    HasDerivAt (fun s => compactEulerPairDensity c g φ W t (s,r)) 0 0 := by
  let E (s : ℝ) := fieldEq c (g s) (φ s) (t,r)
  have hM (i j : Index) : HasDerivAt (fun s => (E s).1 i j) 0 0 := by
    let entry : Tensor →L[ℝ] ℝ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_id.matrix_elem i j }
    let L := entry.comp (ContinuousLinearMap.fst ℝ Tensor ℝ)
    have h := L.hasFDerivAt.comp_hasDerivAt 0 hD
    change HasDerivAt (fun s => (E s).1 i j) (L (0 : Tensor × ℝ)) 0 at h
    rw [show L (0 : Tensor × ℝ) = 0 from L.map_zero] at h
    exact h
  have hS : HasDerivAt (fun s => (E s).2) 0 0 := by
    let L := ContinuousLinearMap.snd ℝ Tensor ℝ
    have h := L.hasFDerivAt.comp_hasDerivAt 0 hD
    change HasDerivAt (fun s => (E s).2) (L (0 : Tensor × ℝ)) 0 at h
    rw [show L (0 : Tensor × ℝ) = 0 from L.map_zero] at h
    exact h
  have hM₀ (i j : Index) : (E 0).1 i j = 0 := by simp [E,hZero]
  have hS₀ : (E 0).2 = 0 := congrArg Prod.snd hZero
  have hPairM : HasDerivAt (fun s => contract (E s).1 ((W s).1 (t,r))) 0 0 := by
    unfold contract
    have h (i j : Index) : HasDerivAt (fun s => (E s).1 i j * (W s).1 (t,r) i j) 0 0 := by
      simpa only [hM₀,zero_mul,add_zero] using (hM i j).fun_mul (hWM i j).hasDerivAt
    simpa only [Finset.sum_const_zero] using
      HasDerivAt.fun_sum (u := (Finset.univ : Finset Index)) fun i _ =>
        HasDerivAt.fun_sum (u := (Finset.univ : Finset Index)) fun j _ => h i j
  have hPairS : HasDerivAt (fun s => (E s).2 * (W s).2 (t,r)) 0 0 := by
    simpa only [hS₀,zero_mul,add_zero] using hS.fun_mul hWS.hasDerivAt
  have hPair₀ : contract (E 0).1 ((W 0).1 (t,r)) + (E 0).2 * (W 0).2 (t,r) = 0 := by
    simp only [contract,hM₀,hS₀,zero_mul,Finset.sum_const_zero,add_zero]
  simpa only [compactEulerPairDensity,E,hPair₀,zero_mul,add_zero] using
    (hPairM.fun_add hPairS).fun_mul hρ.hasDerivAt

end QG.Scalar.Fields
