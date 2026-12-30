import QG.Scalar.Scattering.Collision.Generators.BoundedInteraction
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong stability of the interaction evolution under uniformly bounded approximations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {H : Hilbert}

/-- A uniform operator bound lets both the operator and the vector vary
under strong convergence. -/
theorem tendsto_apply_of_uniform_bound {ι : Type*} {l : Filter ι} {A : ι → Op H} {C : ℝ}
    (hC : ∀ i, ‖A i‖ ≤ C) {u : ι → H.E} {v w : H.E}
    (hu : Tendsto u l (𝓝 v)) (hA : Tendsto (fun i => A i v) l (𝓝 w)) :
    Tendsto (fun i => A i (u i)) l (𝓝 w) := by
  have hv := tendsto_zero_iff_norm_tendsto_zero.mp (by
    simpa only [sub_self] using hu.sub_const v :
      Tendsto (fun i => u i - v) l (𝓝 (0 : H.E)))
  have hsmall : Tendsto (fun i => A i (u i - v)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun i => (A i).le_of_opNorm_le (hC i) _) ?_
    simpa only [mul_zero] using hv.const_mul C
  simpa only [map_sub, sub_add_cancel, zero_add] using hsmall.add hA

namespace StrongVolterra.Coefficient

private theorem norm_term_le_of_bound (K : Coefficient H) {C : ℝ≥0} (hC : K.bound ≤ C)
    (v : H.E) (n : ℕ) (t : ℝ) :
    ‖K.term v n t‖ ≤ ((C : ℝ) * |t|)^n / (n.factorial : ℝ) * ‖v‖ := by
  refine (K.norm_term_le v n t).trans ?_
  have h : (K.bound : ℝ) ≤ C := hC
  gcongr

/-- Uniformly bounded coefficients which converge strongly at each time
give strong convergence of the signed Volterra evolution. -/
theorem solve_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (K : ι → Coefficient H) (L : Coefficient H) {C : ℝ≥0}
    (hC : ∀ i, (K i).bound ≤ C)
    (hK : ∀ t v, Tendsto (fun i => (K i).op t v) l (𝓝 (L.op t v))) (t : ℝ) (v : H.E) :
    Tendsto (fun i => (K i).solve v t) l (𝓝 (L.solve v t)) := by
  have hKnorm (s : ℝ) (i : ι) : ‖(K i).op s‖ ≤ (C : ℝ) :=
    ((K i).norm_le s).trans (hC i)
  have hterm (n : ℕ) (r : ℝ) : Tendsto (fun i => (K i).term v n r) l (𝓝 (L.term v n r)) := by
    induction n generalizing r with
    | zero => exact tendsto_const_nhds
    | succ n ih =>
      let major (s : ℝ) := (C : ℝ) * (((C : ℝ) * |s|)^n / (n.factorial : ℝ) * ‖v‖)
      have hmajor : Continuous major := by unfold major; fun_prop
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) major
      · exact Eventually.of_forall fun i =>
          ((K i).continuous_apply ((K i).continuous_term v n)).aestronglyMeasurable
      · exact Eventually.of_forall fun i => ae_of_all _ fun s _ =>
          (((K i).op s).le_of_opNorm_le (hKnorm s i) _).trans
            (mul_le_mul_of_nonneg_left ((K i).norm_term_le_of_bound (hC i) v n s) C.coe_nonneg)
      · exact hmajor.intervalIntegrable 0 r
      · exact ae_of_all _ fun s _ =>
          tendsto_apply_of_uniform_bound (hKnorm s) (ih s) (hK s (L.term v n s))
  exact tendsto_tsum_of_dominated_convergence
    ((Real.summable_pow_div_factorial ((C : ℝ) * |t|)).mul_right ‖v‖)
    (fun n => hterm n t) (Eventually.of_forall fun i n => (K i).norm_term_le_of_bound (hC i) v n t)

end StrongVolterra.Coefficient

namespace BoundedInteraction.Group

/-- The interaction evolution converges strongly when the free groups and
the bounded perturbations converge strongly with a common perturbation bound. -/
theorem orbit_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (G : ι → Group H) (L : Group H) (B : ι → Op H) (T : Op H) {C : ℝ≥0}
    (hB : ∀ i, ‖B i‖₊ ≤ C)
    (hG : ∀ t v, Tendsto (fun i => (G i).U t v) l (𝓝 (L.U t v)))
    (hT : ∀ v, Tendsto (fun i => B i v) l (𝓝 (T v))) (t : ℝ) (v : H.E) :
    Tendsto (fun i => (G i).orbit (B i) t v) l (𝓝 (L.orbit T t v)) := by
  have hunitary (s : ℝ) (i : ι) : ‖unitaryOp ((G i).U s)‖ ≤ 1 :=
    (unitaryOp ((G i).U s)).opNorm_le_bound zero_le_one fun w => by
      change ‖(G i).U s w‖ ≤ 1 * ‖w‖
      rw [norm_map, one_mul]
  have hcoeff (s : ℝ) (w : H.E) :
      Tendsto (fun i => ((G i).coefficient (B i)).op s w) l (𝓝 ((L.coefficient T).op s w)) := by
    simp only [coefficient_apply]
    refine tendsto_apply_of_uniform_bound (hunitary (-s)) ?_ (hG (-s) _)
    exact (tendsto_apply_of_uniform_bound (fun i => (hB i : (‖B i‖ : ℝ) ≤ C))
      (hG s w) (hT _)).const_smul Complex.I
  refine tendsto_apply_of_uniform_bound (hunitary t) ?_ (hG t _)
  exact StrongVolterra.Coefficient.solve_tendsto (fun i => (G i).coefficient (B i))
    (L.coefficient T) hB hcoeff t v

end BoundedInteraction.Group

end QG.Scalar.Scattering
