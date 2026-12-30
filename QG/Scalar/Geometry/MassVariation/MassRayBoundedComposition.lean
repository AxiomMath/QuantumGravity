import QG.Scalar.Geometry.MassVariation.MassRayDirichletEvaluation
import Mathlib.Analysis.Calculus.MeanValue

/-! Smooth finite-dimensional composition on bounded continuous spatial
fields. Compactness gives a common Taylor bound in the supremum norm. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped ContDiff Topology BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048

universe u

variable {A : Type*} {E F : Type u} [TopologicalSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous finite-dimensional function maps each bounded continuous
field to a bounded continuous field. -/
def boundedComposition (f : E → F) (hf : Continuous f) (u : A →ᵇ E) : A →ᵇ F := by
  have K := (isCompact_closedBall (0 : E) ‖u‖).exists_bound_of_continuousOn hf.continuousOn
  exact BoundedContinuousFunction.ofNormedAddCommGroup (f ∘ u) (hf.comp u.continuous)
    K.choose fun x => K.choose_spec (u x) (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using u.norm_coe_le_norm x)

omit [NormedSpace ℝ F] in
@[simp] theorem boundedComposition_apply (f : E → F) (hf : Continuous f) (u : A →ᵇ E) (x : A) :
    boundedComposition f hf u x = f (u x) := rfl

omit [FiniteDimensional ℝ E] in
private def boundedPointwiseApply (D : A →ᵇ (E →L[ℝ] F)) (u : A →ᵇ E) : A →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => D x (u x)) (D.continuous.clm_apply u.continuous) (‖D‖ * ‖u‖) fun x =>
      ((D x).le_opNorm (u x)).trans (mul_le_mul (D.norm_coe_le_norm x)
        (u.norm_coe_le_norm x) (norm_nonneg (u x)) (norm_nonneg D))

omit [FiniteDimensional ℝ E] in
private def boundedApplyCLM : (A →ᵇ (E →L[ℝ] F)) →L[ℝ] (A →ᵇ E) →L[ℝ] (A →ᵇ F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (boundedPointwiseApply (A := A) (E := E) (F := F))
      (fun a b u => by apply BoundedContinuousFunction.ext; intro x; rfl) (fun r D u => by apply BoundedContinuousFunction.ext; intro x; rfl)
      (fun D a b => by apply BoundedContinuousFunction.ext; intro x; exact (D x).map_add (a x) (b x))
      (fun r D u => by apply BoundedContinuousFunction.ext; intro x; exact (D x).map_smul r (u x)))
    1 fun D u => by
      rw [one_mul]
      change ‖boundedPointwiseApply D u‖ ≤ ‖D‖ * ‖u‖
      exact (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg D) (norm_nonneg u))).mpr
        fun x => show ‖D x (u x)‖ ≤ ‖D‖ * ‖u‖ from ((D x).le_opNorm (u x)).trans (mul_le_mul (D.norm_coe_le_norm x)
          (u.norm_coe_le_norm x) (norm_nonneg (u x)) (norm_nonneg D))

omit [FiniteDimensional ℝ E] in
@[simp] private theorem boundedApplyCLM_apply
    (D : A →ᵇ (E →L[ℝ] F)) (u : A →ᵇ E) (x : A) :
    boundedApplyCLM D u x = D x (u x) := rfl

/-- The differential of composition acts pointwise, with a remainder
uniform in the underlying spatial point. -/
theorem hasFDerivAt_boundedComposition [Nonempty A] {f : E → F} (hf : ContDiff ℝ 1 f) (u : A →ᵇ E) :
    HasFDerivAt (boundedComposition f hf.continuous)
      (boundedApplyCLM (boundedComposition (fderiv ℝ f) (hf.continuous_fderiv (by norm_num)) u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let K := Metric.closedBall (0 : E) (‖u‖ + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  obtain ⟨r, hr, huni⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hD.continuousOn) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : A →ᵇ E) (lt_min hr zero_lt_one)] with h hh
  have hn : ‖h‖ < min r 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hrh : ‖h‖ < r := hn.trans_le (min_le_left _ _)
  have h₁ : ‖h‖ ≤ 1 := hn.le.trans (min_le_right _ _)
  apply (BoundedContinuousFunction.norm_le_of_nonempty).mpr
  intro x
  let v := u x
  let L := fderiv ℝ f v
  let S := Metric.closedBall v ‖h‖
  have hsubset (y : E) (hy : y ∈ S) : y ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖y‖ ≤ ‖y-v‖ + ‖v‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + ‖u‖ := add_le_add ((Metric.mem_closedBall.mp hy : dist y v ≤ ‖h‖).trans h₁ |>
        fun h => by simpa only [dist_eq_norm] using h) (u.norm_coe_le_norm x)
      _ = ‖u‖ + 1 := add_comm _ _
  have hv : v ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have hhx : v + h x ∈ S := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact h.norm_coe_le_norm x
  let G (y : E) := f y - L y
  have hg (y : E) : HasFDerivAt G (fderiv ℝ f y - L) y :=
    ((hf.differentiable one_ne_zero y).hasFDerivAt).sub L.hasFDerivAt
  have hb (y : E) (hy : y ∈ S) : ‖fderiv ℝ G y‖ ≤ ε := by
    rw [(hg y).fderiv, ← dist_eq_norm]
    exact (huni y (hsubset y hy) v (hsubset v hv) ((Metric.mem_closedBall.mp hy).trans_lt hrh)).le
  have H := (convex_closedBall v ‖h‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hg y).differentiableAt) hb hv hhx
  have he : G (v + h x) - G v = f (v + h x) - f v - L (h x) := by
    simp only [G, map_add]
    abel
  rw [he, add_sub_cancel_left] at H
  simpa only [BoundedContinuousFunction.sub_apply, boundedComposition_apply, boundedApplyCLM_apply,
    BoundedContinuousFunction.add_apply, v, L] using
    H.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm x) hε.le)

/-- Smooth finite-dimensional composition is smooth in the supremum norm
at each finite order. -/
theorem boundedComposition_contDiff [Nonempty A] {f : E → F} (hf : ∀ n : ℕ, ContDiff ℝ n f) (n : ℕ) :
    ContDiff ℝ n (boundedComposition (A := A) f (hf 0).continuous) := by
  induction n generalizing F with
  | zero =>
    apply contDiff_zero.mpr
    exact continuous_iff_continuousAt.mpr fun u => (hasFDerivAt_boundedComposition (hf 1) u).continuousAt
  | succ n ih =>
    have hd (m : ℕ) : ContDiff ℝ m (fderiv ℝ f) :=
      (hf (m+1)).fderiv_right (by norm_cast)
    have h (u : A →ᵇ E) := hasFDerivAt_boundedComposition (hf 1) u
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun u => (h u).differentiableAt, by simp, ?_⟩
    have hder : fderiv ℝ (boundedComposition f (hf 0).continuous) =
        boundedApplyCLM ∘ boundedComposition (fderiv ℝ f) (hd 0).continuous :=
      funext fun u => (h u).fderiv
    rw [hder]
    exact boundedApplyCLM.contDiff.comp (ih hd)

end QG.Scalar.Geometry.Dirichlet
