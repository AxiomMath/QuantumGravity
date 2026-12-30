import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Strong convergence of uniformly bounded, eventually nested cutoffs. -/

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- On a fixed input, eventual stabilization of the cutoff outputs and norm
convergence through an injective bounded map imply norm convergence of the cutoffs. -/
theorem newton_cutoff_closure
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (D : E →L[ℝ] F) (hD : Function.Injective D) (T : ℕ → E →L[ℝ] E)
    {M : ℝ} (hT : ∀ n, ‖T n‖ ≤ M) (x : E)
    (hnest : ∀ m, ∀ᶠ n in atTop, T n (T m x) = T m x)
    (himp : Tendsto (fun n => D (T n x)) atTop (𝓝 (D x))) :
    Tendsto (fun n => T n x) atTop (𝓝 x) := by
  let S : Submodule ℝ E :=
    { carrier := {z | Tendsto (fun n => T n z) atTop (𝓝 z)}
      zero_mem' := by
        simpa only [Set.mem_ofPred_eq, map_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : E)) atTop (𝓝 0))
      add_mem' := by
        intro u v hu hv
        simpa only [Set.mem_ofPred_eq, map_add] using hu.add hv
      smul_mem' := by
        intro c u hu
        simpa only [Set.mem_ofPred_eq, map_smul] using hu.const_smul c }
  have hclosed : IsClosed (S : Set E) := by
    apply Equicontinuous.isClosed_setOfPred_tendsto _ continuous_id
    refine (LipschitzWith.uniformEquicontinuous _ M.toNNReal fun n =>
      (T n).lipschitzWith.weaken ?_).equicontinuous
    exact NNReal.coe_le_coe.mp ((hT n).trans (Real.le_coe_toNNReal M))
  have hmem (m : ℕ) : T m x ∈ S :=
    tendsto_const_nhds.congr' (EventuallyEq.symm (hnest m))

  have hdense : DenseRange D.adjoint := by
    change Dense (D.adjoint.range : Set E)
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    have hker : D.ker = ⊥ := LinearMap.ker_eq_bot.mpr hD
    rw [← D.orthogonal_ker, hker, Submodule.bot_orthogonal_eq_top]
  have hweak (v : E) : Tendsto (fun n => ⟪T n x, v⟫_ℝ) atTop (𝓝 ⟪x, v⟫_ℝ) := by
    have hequi : Equicontinuous (fun n v => ⟪T n x, v⟫_ℝ) := by
      refine (LipschitzWith.uniformEquicontinuous _ (M * ‖x‖).toNNReal fun n =>
        (innerSL ℝ (T n x)).lipschitzWith.weaken ?_).equicontinuous
      apply NNReal.coe_le_coe.mp
      rw [coe_nnnorm, innerSL_apply_norm]
      have hbound : ‖T n x‖ ≤ M * ‖x‖ :=
        ((T n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hT n) (norm_nonneg x))
      exact hbound.trans (Real.le_coe_toNNReal _)
    refine closure_minimal ?_ (hequi.isClosed_setOfPred_tendsto (innerSL ℝ x).continuous)
      (hdense v)
    rintro _ ⟨w, rfl⟩
    change Tendsto (fun n => ⟪T n x, D.adjoint w⟫_ℝ) atTop (𝓝 ⟪x, D.adjoint w⟫_ℝ)
    simpa only [D.adjoint_inner_right] using
      (himp.inner (tendsto_const_nhds (x := w)))

  have : CompleteSpace S := hclosed.completeSpace_coe
  have hx : x ∈ Sᗮᗮ := by
    refine (Sᗮ.mem_orthogonal' x).mpr fun v hv => ?_
    have hzero : ∀ᶠ n in atTop, ⟪T n x, v⟫_ℝ = 0 :=
      Eventually.of_forall fun n => S.inner_right_of_mem_orthogonal (hmem n) hv
    exact tendsto_nhds_unique (hweak v) (tendsto_const_nhds.congr' (EventuallyEq.symm hzero))
  rw [S.orthogonal_orthogonal] at hx
  exact hx

end QG.Scalar.Fields
