import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! First Fréchet derivatives of translations in the supremum norm. -/

noncomputable section

open Filter
open scoped BoundedContinuousFunction Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Translate a bounded continuous function by subtracting the center. -/
def newtonWindowTranslate (f : E →ᵇ F) (b : E) : E →ᵇ F :=
  f.compContinuous ⟨(· - b), continuous_id.sub continuous_const⟩

@[simp] theorem newtonWindowTranslate_apply (f : E →ᵇ F) (b p : E) :
    newtonWindowTranslate f b p = f (p - b) := rfl

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Turn a bounded continuous field of linear maps into a continuous linear
map taking a direction to a bounded continuous function of position. -/
def newtonWindowEvalField : (E →ᵇ (E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] (E →ᵇ F)) := by
  let evaluate (U : E →ᵇ (E →L[ℝ] F)) (v : E) : E →ᵇ F :=
    (ContinuousLinearMap.apply ℝ F v).compLeftContinuousBounded E U
  let L : (E →ᵇ (E →L[ℝ] F)) →ₗ[ℝ] E →ₗ[ℝ] (E →ᵇ F) := LinearMap.mk₂ ℝ evaluate
    (fun U V v => BoundedContinuousFunction.ext fun p => by
      change (U p + V p) v = U p v + V p v
      rfl)
    (fun a U v => BoundedContinuousFunction.ext fun p => by
      change (a • U p) v = a • U p v
      rfl)
    (fun U v w => BoundedContinuousFunction.ext fun p => by
      change U p (v + w) = U p v + U p w
      exact map_add (U p) v w)
    (fun a U v => BoundedContinuousFunction.ext fun p => by
      change U p (a • v) = a • U p v
      exact map_smul (U p) a v)
  refine LinearMap.mkContinuous₂ (E := E →ᵇ (E →L[ℝ] F)) (F := E) (G := E →ᵇ F)
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) L 1 fun U v => ?_
  change ‖evaluate U v‖ ≤ 1 * ‖U‖ * ‖v‖
  rw [one_mul]
  refine (BoundedContinuousFunction.norm_le (f := evaluate U v)
    (mul_nonneg (norm_nonneg U) (norm_nonneg v))).mpr fun p => ?_
  change ‖U p v‖ ≤ ‖U‖ * ‖v‖
  exact ((U p).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm U p) (norm_nonneg v))

@[simp] theorem newtonWindowEvalField_apply (U : E →ᵇ (E →L[ℝ] F)) (v p : E) :
    newtonWindowEvalField U v p = U p v := rfl

/-- Uniform continuity of the pointwise derivative controls the Taylor
remainder uniformly over all evaluation points. -/
theorem hasFDerivAt_newtonWindowTranslate {f : E →ᵇ F} {f' : E →ᵇ (E →L[ℝ] F)}
    (hf : ∀ p, HasFDerivAt f (f' p) p) (hUniform : UniformContinuous f') (b : E) :
    HasFDerivAt (newtonWindowTranslate f)
      (-newtonWindowEvalField (newtonWindowTranslate f' b)) b := by
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨δ, hδ, hClose⟩ := Metric.uniformContinuous_iff.mp hUniform ε hε
  filter_upwards [Metric.ball_mem_nhds b (half_pos hδ)] with c hc
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro p
  have hDiff : (p - c) - (p - b) = -(c - b) := by abel
  have hCenter : p - b ∈ Metric.closedBall (p - b) (δ / 2) :=
    Metric.mem_closedBall_self (half_pos hδ).le
  have hPoint : p - c ∈ Metric.closedBall (p - b) (δ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hDiff, norm_neg, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hc).le
  have hBound (q : E) (hq : q ∈ Metric.closedBall (p - b) (δ / 2)) :
      ‖f' q - f' (p - b)‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hClose ((Metric.mem_closedBall.mp hq).trans_lt (half_lt_self hδ))).le
  have hTaylor := (convex_closedBall (p - b) (δ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun q _ => (hf q).hasFDerivWithinAt) hBound hCenter hPoint
  rw [hDiff, map_neg, norm_neg] at hTaylor
  simpa only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.neg_apply, neg_apply,
    newtonWindowEvalField_apply, newtonWindowTranslate_apply] using hTaylor

end QG.Scalar.Laboratory
