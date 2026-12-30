import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.ContinuousMap.Compact

/-! Smooth pointwise composition on the Banach space of continuous paths. -/

noncomputable section
open Set Filter Metric Asymptotics
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

universe u v

variable {K : Type v} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def pathCompose (f : C(E,F)) (w : C(K,E)) : C(K,F) :=
  f.comp w

omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F] in
private theorem continuous_pathCompose (f : C(E,F)) :
    Continuous (pathCompose (K := K) f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp continuous_eval

private def pathApply (D : C(K,E →L[ℝ] F)) : C(K,E) →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous
    { toFun := fun w => ⟨fun t => D t (w t), D.continuous.clm_apply w.continuous⟩
      map_add' := by intro v w; ext t; exact (D t).map_add _ _
      map_smul' := by intro r w; ext t; exact (D t).map_smul _ _ }
    ‖D‖
    (fun w => (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg D) (norm_nonneg w))).2 fun t =>
      ((D t).le_opNorm (w t)).trans (mul_le_mul
        (D.norm_coe_le_norm t) (w.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg D)))

omit [ProperSpace E] in
private theorem pathApply_apply (D : C(K,E →L[ℝ] F)) (w : C(K,E)) (t : K) :
    pathApply D w t = D t (w t) := rfl

private def pathApplyL : C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) := by
  let L : C(K,E →L[ℝ] F) →ₗ[ℝ] (C(K,E) →L[ℝ] C(K,F)) :=
    { toFun := pathApply
      map_add' := by
        intro D G
        apply ContinuousLinearMap.ext
        intro w
        ext t
        rfl
      map_smul' := by
        intro r D
        apply ContinuousLinearMap.ext
        intro w
        ext t
        rfl }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(K,E →L[ℝ] F)) (F := C(K,E) →L[ℝ] C(K,F)) L 1 (fun D => ?_)
  rw [one_mul]
  change ‖pathApply D‖ ≤ ‖D‖
  apply ContinuousLinearMap.opNorm_le_bound (pathApply D) (norm_nonneg D)
  intro w
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  rw [pathApply_apply]
  exact ((D t).le_opNorm (w t)).trans (mul_le_mul
    (D.norm_coe_le_norm t) (w.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg D))

private theorem hasFDerivAt_pathCompose {f : C(E,F)} {D : C(E,E →L[ℝ] F)}
    (hDf : ∀ x, HasFDerivAt f (D x) x) (w : C(K,E)) :
    HasFDerivAt (pathCompose f) (pathApply (D.comp w)) w := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  let B := closedBall (0 : E) (‖w‖+1)
  have hUC := (isCompact_closedBall (0 : E) (‖w‖+1)).uniformContinuousOn_of_continuous
    D.continuous.continuousOn
  obtain ⟨δ,hδ,hNear⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  filter_upwards [ball_mem_nhds w (lt_min hδ zero_lt_one)] with y hy
  rw [mem_ball,dist_eq_norm] at hy
  change ‖pathCompose f y - pathCompose f w - pathApply (D.comp w) (y-w)‖ ≤ ε * ‖y-w‖
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro t
  have hyt : y t ∈ ball (w t) (min δ 1) :=
    mem_ball.mpr ((show dist (y t) (w t) ≤ ‖y-w‖ by
      rw [dist_eq_norm]
      exact (y-w).norm_coe_le_norm t).trans_lt hy)
  have hwt : w t ∈ B := by
    rw [mem_closedBall,dist_zero_right]
    exact (w.norm_coe_le_norm t).trans (le_add_of_nonneg_right zero_le_one)
  have hSmall (z : E) (hz : z ∈ ball (w t) (min δ 1)) : ‖D z - D (w t)‖ ≤ ε := by
    have hb : z ∈ B := by
      rw [mem_closedBall, ← dist_zero_right]
      exact (dist_triangle z (w t) 0).trans ((add_le_add
        ((mem_ball.mp hz).le.trans (min_le_right _ _)) (by rw [dist_zero_right]; exact w.norm_coe_le_norm t)).trans_eq (add_comm _ _))
    rw [← dist_eq_norm]
    exact (hNear z hb (w t) hwt ((mem_ball.mp hz).trans_le (min_le_left _ _))).le
  let r (z : E) := f z - D (w t) (z-w t)
  have hDer (z : E) : HasFDerivAt r (D z - D (w t)) z := by
    have h := ((D (w t)).hasFDerivAt (x := z-w t)).comp z
      ((hasFDerivAt_id z).sub (hasFDerivAt_const (w t) z))
    rw [sub_zero,ContinuousLinearMap.comp_id] at h
    exact (hDf z).sub h
  have hM := (convex_ball (w t) (min δ 1)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hDer z).differentiableAt)
    (fun z hz => (hDer z).fderiv.symm ▸ hSmall z hz)
    (mem_ball_self (lt_min hδ zero_lt_one)) hyt
  rw [show r (y t) - r (w t) = f (y t) - f (w t) - D (w t) (y t-w t) by
    simp only [r,sub_self,map_zero,sub_zero]; abel] at hM
  simp only [ContinuousMap.sub_apply,pathCompose,ContinuousMap.comp_apply,pathApply_apply]
  exact hM.trans (mul_le_mul_of_nonneg_left ((y-w).norm_coe_le_norm t) hε.le)

theorem contDiff_pathCompose (f : C(E,F)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pathCompose (K := K) f) := by
  have hNat (n : ℕ) {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (g : C(E,G)) (hg : ContDiff ℝ n g) : ContDiff ℝ n (pathCompose (K := K) g) := by
    induction n generalizing G with
    | zero =>
      exact contDiff_zero.mpr (continuous_pathCompose g)
    | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at hg ⊢
      obtain ⟨hD,_,hG⟩ := hg
      let D : C(E,E →L[ℝ] G) := ⟨fderiv ℝ g,hG.continuous⟩
      have hComp := ih D hG
      have hDer (w : C(K,E)) := hasFDerivAt_pathCompose (D := D)
        (f := g) (fun x => (hD x).hasFDerivAt) w
      refine ⟨fun w => (hDer w).differentiableAt, ?_, ?_⟩
      · simp
      · convert (pathApplyL (K := K) (E := E) (F := G)).contDiff.comp hComp using 1
        funext w
        change fderiv ℝ (pathCompose g) w = pathApply (D.comp w)
        exact (hDer w).fderiv
  exact contDiff_infty.mpr fun n => hNat n f (contDiff_infty.mp hf n)

end QG.Scalar.Geometry
