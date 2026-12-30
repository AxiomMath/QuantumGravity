import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleSolidAngle
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular

/-! The odd temporal shift projected on the original solid-angle cut. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Geometry (partialD_mul partialD_smooth partialD_sum)
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private coordinate_partial coordinate_smooth
  from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private axis_decomposition from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAngularProjection
open private solidAngle_integral_hasDerivAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleSolidAngle

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The normalized temporal shift differentiates to the odd projection of
the symmetrized spatial derivative. -/
theorem stationMomentum_shift
    (H : Harmonics) (m : ModeIndex) (hm : m.type = .odd)
    (V : Vector3) (hV : ∀ i, ContDiff ℝ 1 (V i)) {r : ℝ} (hr : 0 < r) :
    let X := oddCurl (H.atMode m)
    HasDerivAt (fun s => (∫ n : Angle, ∑ j : Axis,
      V j (s • n.val) * X n.val j ∂solid) / (s * angular m))
      ((∫ n : Angle, ∑ j : Axis, (∑ i : Axis, (partialD (V j) i (r • n.val) +
        partialD (V i) j (r • n.val)) * n.val i) * X n.val j ∂solid) / (r * angular m)) r := by
  intro X
  let F (p : Angle × ℝ) := ∑ j : Axis, V j (p.2 • p.1.val) * X p.1.val j
  let D (p : Angle × ℝ) := ∑ j : Axis,
    (∑ i : Axis, partialD (V j) i (p.2 • p.1.val) * p.1.val i) * X p.1.val j
  let C (p : Angle × ℝ) := ∑ j : Axis,
    (∑ i : Axis, partialD (V i) j (p.2 • p.1.val) * p.1.val i) * X p.1.val j
  have hX (j : Axis) : Continuous (fun x : Space3 => X x j) :=
    continuous_iff_continuousAt.mpr fun x => (seedOddCurl_contDiffAt H m j x).continuousAt
  have hAngle : Continuous (fun p : Angle × ℝ => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hPoint : Continuous (fun p : Angle × ℝ => p.2 • p.1.val) :=
    continuous_snd.smul hAngle
  have hF : Continuous F := continuous_finsetSum _ fun j _ =>
    ((hV j).continuous.comp hPoint).mul ((hX j).comp hAngle)
  have hEntry (i j k : Axis) : Continuous (fun p : Angle × ℝ =>
      partialD (V j) i (p.2 • p.1.val) * p.1.val k) :=
    ((partialD_smooth (m := 0) (hV j) i).continuous.comp hPoint).mul
      ((coordinate_smooth k 0).continuous.comp hAngle)
  have hD : Continuous D := continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun i _ => hEntry i j i).mul ((hX j).comp hAngle)
  have hC : Continuous C := continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun i _ => hEntry j i i).mul ((hX j).comp hAngle)
  have hApply (f : Function3) (x w : Space3) :
      fderiv ℝ f x w = ∑ i : Axis, partialD f i x * w i := by
    conv_lhs => rw [← axis_decomposition w]
    simp only [map_sum, map_smul, smul_eq_mul, partialD, mul_comm]
  have hDeriv : HasDerivAt (fun s => ∫ n : Angle, F (n,s) ∂solid)
      (∫ n : Angle, D (n,r) ∂solid) r := by
    apply solidAngle_integral_hasDerivAt hr hF.continuousOn hD.continuousOn
    intro n s _
    have hRay : HasDerivAt (fun t : ℝ => t • n.val) n.val s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const n.val
    apply HasDerivAt.fun_sum
    intro j _
    simpa only [Function.comp_apply, hApply] using
      ((((hV j).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hRay).mul_const
        (X n.val j))
  let W (i : Axis) (x : Space3) := V i (r • x)
  let f (x : Space3) := ∑ i : Axis, x i * W i x
  let L : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
  have hW (i : Axis) : ContDiff ℝ 1 (W i) := (hV i).comp L.contDiff
  have hf : ContDiff ℝ 1 f := ContDiff.sum fun i _ => (coordinate_smooth i 1).mul (hW i)
  have hPartial (i j : Axis) (x : Space3) :
      partialD (W i) j x = r * partialD (V i) j (r • x) := by
    have hL : HasFDerivAt (fun y : Space3 => r • y) L x := L.hasFDerivAt
    have h := ((hV i).differentiable one_ne_zero (r • x)).hasFDerivAt.comp x hL
    change HasFDerivAt (W i) _ x at h
    rw [partialD, h.fderiv, ContinuousLinearMap.comp_apply]
    change (fderiv ℝ (V i) (r • x)) (r • axis j) = _
    exact map_smul _ _ _
  have hGrad (j : Axis) (x : Space3) :
      partialD f j x = V j (r • x) + r * ∑ i : Axis, partialD (V i) j (r • x) * x i := by
    let g (i : Axis) (y : Space3) := y i * W i y
    have hg (i : Axis) : DifferentiableAt ℝ (g i) x :=
      (((coordinate_smooth i 1).mul (hW i)).differentiable one_ne_zero x)
    change partialD (fun y => ∑ i : Axis, g i y) j x = _
    rw [partialD_sum Finset.univ (fun i _ => hg i)]
    have he (i : Axis) :
        partialD (g i) j x = r * (partialD (V i) j (r • x) * x i) +
          (if i = j then W i x else 0) := by
      change partialD (fun y : Space3 => y i * W i y) j x = _
      rw [partialD_mul ((coordinate_smooth i 1).differentiable one_ne_zero x)
        ((hW i).differentiable one_ne_zero x), coordinate_partial, hPartial]
      simp only [mul_ite, mul_one, mul_zero]
      ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, W]
    exact add_comm _ _
  have hGradPoint (n : Angle) :
      fderiv ℝ f n.val (X n.val) = F (n,r) + r * C (n,r) := by
    simp only [hApply, hGrad, F, C, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
  have hIntegrable {G : Angle × ℝ → ℝ} (hG : Continuous G) :
      Integrable (fun n : Angle => G (n,r)) solid := by
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
    exact (hG.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hZero := oddCurl_gradient_solid_integral (H.smooth m.degree m.component 2) hf
  change (∫ n : Angle, fderiv ℝ f n.val (X n.val) ∂solid) = 0 at hZero
  rw [integral_congr_ae (ae_of_all solid hGradPoint), integral_add (hIntegrable hF) ((hIntegrable hC).const_mul r),
    integral_const_mul] at hZero
  have hAngular : angular m ≠ 0 := by
    have hDegree : 2 ≤ m.degree := m.high (by rw [hm]; decide)
    unfold angular
    exact mul_ne_zero (by exact_mod_cast (show m.degree ≠ 0 by omega)) (by positivity)
  have hSym (n : Angle) :
      (∑ j : Axis, (∑ i : Axis, (partialD (V j) i (r • n.val) +
        partialD (V i) j (r • n.val)) * n.val i) * X n.val j) = D (n,r) + C (n,r) := by
    simp only [D, C, add_mul, Finset.sum_add_distrib]
  rw [integral_congr_ae (ae_of_all solid hSym), integral_add (hIntegrable hD) (hIntegrable hC)]
  convert hDeriv.fun_div ((hasDerivAt_id' r).mul_const (angular m))
    (mul_ne_zero hr.ne' hAngular) using 1
  have hCancel : (∫ n : Angle, F (n,r) ∂solid) =
      -(r * ∫ n : Angle, C (n,r) ∂solid) := eq_neg_of_add_eq_zero_left hZero
  rw [hCancel]
  simp only [one_mul]
  field_simp [hr.ne', hAngular]
  ring

end QG.Scalar.Measurements.Stations
