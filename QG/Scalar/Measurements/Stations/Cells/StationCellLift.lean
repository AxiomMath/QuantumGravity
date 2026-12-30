import Mathlib.Analysis.Analytic.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-! Lifting an analytic germ to a germ acting pointwise on continuous functions. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private def liftMultilinear {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {n : ℕ} (p : E [×n]→L[ℝ] ℝ) :
    MultilinearMap ℝ (fun _ : Fin n => C(X, E)) C(X, ℝ) where
  toFun g := ⟨fun x => p (fun i => g i x),
    p.coe_continuous.comp (continuous_pi fun i => (g i).continuous)⟩
  map_update_add' := by
    intro _ g i u v
    ext x
    change p (fun j => Function.update g i (u + v) j x) =
      p (fun j => Function.update g i u j x) + p (fun j => Function.update g i v j x)
    simp_rw [Function.apply_update (fun (_ : Fin n) (w : C(X, E)) => w x), ContinuousMap.add_apply]
    exact p.map_update_add (fun j => g j x) i (u x) (v x)
  map_update_smul' := by
    intro _ g i c u
    ext x
    change p (fun j => Function.update g i (c • u) j x) = c • p (fun j => Function.update g i u j x)
    simp_rw [Function.apply_update (fun (_ : Fin n) (w : C(X, E)) => w x), ContinuousMap.smul_apply]
    exact p.map_update_smul (fun j => g j x) i c (u x)

private theorem liftMultilinear_bound {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [CompactSpace X] {n : ℕ} (p : E [×n]→L[ℝ] ℝ)
    (g : Fin n → C(X, E)) : ‖liftMultilinear p g‖ ≤ ‖p‖ * ∏ i, ‖g i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact p.le_opNorm_mul_prod_of_le (fun i => (g i).norm_coe_le_norm x)

/-- An analytic germ at `z` induces an analytic germ at zero on the space of continuous maps
out of a compact space, with the supremum norm. -/
theorem stationCellLift {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [CompactSpace X] {f : E → ℝ} {z : E} (hf : AnalyticAt ℝ f z) :
    ∃ A : C(X, E) → C(X, ℝ), AnalyticAt ℝ A 0 ∧
      ∀ᶠ g in 𝓝 (0 : C(X, E)), ∀ x : X, A g x = f (z + g x) := by
  obtain ⟨p, r, hp⟩ := hf
  let q : FormalMultilinearSeries ℝ C(X, E) C(X, ℝ) := fun n =>
    (liftMultilinear (X := X) (p n)).mkContinuous ‖p n‖ (liftMultilinear_bound (X := X) (p n))
  have hNorm (n : ℕ) : ‖q n‖ ≤ ‖p n‖ :=
    ContinuousMultilinearMap.opNorm_le_bound (f := q n) (norm_nonneg (p n))
      (liftMultilinear_bound (X := X) (p n))
  have hRadius : r ≤ q.radius := hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le hNorm)
  let A : C(X, E) → C(X, ℝ) := q.sum
  have hA : AnalyticAt ℝ A (0 : C(X, E)) :=
    (q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hRadius)).analyticAt
  have hEq : ∀ᶠ g in 𝓝 (0 : C(X, E)), ∀ x : X, A g x = f (z + g x) := by
    filter_upwards [Metric.eball_mem_nhds (0 : C(X, E)) hp.r_pos] with g hg
    intro x
    have hgPoint : g x ∈ Metric.eball (0 : E) r :=
      mem_eball_zero_iff.mpr ((enorm_le_iff_norm_le.mpr (g.norm_coe_le_norm x)).trans_lt
        (mem_eball_zero_iff.mp hg))
    have hgLift : g ∈ Metric.eball (0 : C(X, E)) q.radius := Metric.eball_subset_eball hRadius hg
    have hLiftSum : HasSum (fun n : ℕ => q n (fun _ : Fin n => g)) (q.sum g) :=
      q.hasSum hgLift
    have hEval := (ContinuousMap.evalCLM ℝ (M := ℝ) x).hasSum hLiftSum
    change HasSum (fun n : ℕ => p n (fun _ : Fin n => g x)) (q.sum g x) at hEval
    exact hEval.unique (hp.hasSum hgPoint)
  exact ⟨A, hA, hEq⟩

end QG.Scalar.Measurements.Stations
