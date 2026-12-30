import QG.Scalar.Measurements.Area.Focusing.AreaFocusingOriginalJacobiPath
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingScreenOrientation
import Mathlib.Analysis.Calculus.DSlope

/-! The divided launch extension of the actual projected angular columns. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Geometry (MatVariation)
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

private theorem jacobiPath_hasDerivAt {M : ℝ → Mat3} {V : Mat3} {t : ℝ}
    (h : MatVariation (fun s => M (t+s)) V) : HasDerivAt M V t := by
  let e : (Axis → Axis → ℝ) ≃L[ℝ] Mat3 :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hPi : HasDerivAt (fun s => fun i j => M s i j) (fun i j => V i j) t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    have hTime : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id' t).sub_const t
    have hSum (s : ℝ) : t + (s-t) = s := by ring
    simpa only [Function.comp_def, hSum, one_smul] using
      HasDerivAt.scomp_of_eq (h := fun s : ℝ => s-t) t (h i j) hTime (sub_self t).symm
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hPi

/-- The slope of the actual padded matrix is continuous through the signed
vertex with launch value the tangent projector. Off the vertex it is the
projected angular column matrix divided by affine time. -/
theorem OriginalJacobiPath.dividedLaunch {g : Metric4} {U W : Rays} {n : Space3}
    {I : Set ℝ} (J : OriginalJacobiPath g U W n I) (h0 : (0 : ℝ) ∈ I) :
    let D := dslope J.M 0
    ContinuousOn D I ∧ D 0 = Project n ∧
      (∀ t, t ≠ 0 → D t = t⁻¹ • (J.M t - (1-Project n))) ∧
      (∀ t, t ≠ 0 → Project n * D t = D t) ∧
      ∀ t, J.M t = t • D t + (1-Project n) := by
  intro D
  have hM (s : ℝ) (hs : s ∈ I) : HasDerivAt J.M (J.V s) s :=
    jacobiPath_hasDerivAt (J.first s hs)
  have hQuot (s : ℝ) (hs : s ≠ 0) : D s = s⁻¹ • (J.M s - (1-Project n)) := by
    change dslope J.M 0 s = _
    rw [dslope_of_ne _ hs,slope_def_module,sub_zero,J.launch.1]
  refine ⟨?_,?_,hQuot,?_,?_⟩
  · intro s hs
    by_cases hz : s = 0
    · subst s
      exact (continuousAt_dslope_same.mpr (hM 0 hs).differentiableAt).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne hz).mpr (hM s hs).continuousAt).continuousWithinAt
  · change dslope J.M 0 0 = _
    rw [dslope_same,(hM 0 h0).deriv,J.launch.2]
  · intro t ht
    rw [hQuot t ht,Matrix.mul_smul,J.tangent]
  · intro t
    have h := sub_smul_dslope J.M 0 t
    rw [sub_zero,J.launch.1] at h
    rw [h,sub_add_cancel]

/-- The two-sided divided limit is the tangent launch matrix on the same
signed affine slab. -/
theorem OriginalJacobiPath.tendsto_dividedLaunch {g : Metric4} {U W : Rays} {n : Space3}
    {I : Set ℝ} (J : OriginalJacobiPath g U W n I) (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) :
    Tendsto (fun t => t⁻¹ • (J.M t - (1-Project n))) (𝓝[≠] 0) (𝓝 (Project n)) := by
  obtain ⟨hD,hStart,hQuot,_,_⟩ := J.dividedLaunch h0
  have h := (hD.continuousAt (hI.mem_nhds h0)).tendsto
  rw [hStart] at h
  exact (h.mono_left nhdsWithin_le_nhds).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun t ht => hQuot t ht)

/-- The actual padded angular matrix retains its positive orientation
through a positive interval on which the original physical radius is positive. -/
theorem OriginalJacobiPath.det_pos {g : Metric4} {U W : Rays} {I : Set ℝ}
    (n : Angle) (J : OriginalJacobiPath g U W n.val I) (h0 : (0 : ℝ) ∈ I)
    {B : ℝ} (hI : Icc 0 B ⊆ I) (hR : ∀ t ∈ Ioc 0 B, 0 < radiusSq g U t n.val) :
    ∀ t ∈ Ioc 0 B, 0 < (J.M t).det := by
  obtain ⟨hC,hStart,_,hTang,hFact⟩ := J.dividedLaunch h0
  have hGram (t : ℝ) (ht : t ∈ Ioc 0 B) : 0 < ((J.M t)ᵀ * J.M t).det := by
    rw [J.gram t (hI ⟨ht.1.le,ht.2⟩)]
    simpa only [radiusSq, add_sub_assoc] using (Real.sqrt_pos.mp (hR t ht))
  exact affineScreen_det_pos_of_divided_launch n (hC.mono hI) hStart
    (fun t ht => hTang t ht.1.ne') (fun t _ => hFact t) hGram

end QG.Scalar.Laboratory
