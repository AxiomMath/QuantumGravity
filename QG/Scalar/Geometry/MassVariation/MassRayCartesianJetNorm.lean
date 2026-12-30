import QG.Scalar.Geometry.MassVariation.MassRayStrongTranslationOrbit

/-! Compare the finite ordered Cartesian derivatives with their Fréchet
operator norms in the fixed physical spatial coordinates. -/

noncomputable section
open scoped ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem spatialDifferentialWord_ofFn_eq_iteratedFDeriv {n : ℕ} {f : Space3 → V}
    (hf : ContDiff ℝ n f) (d : Fin n → Axis) (x : Space3) :
    spatialDifferentialWord f (List.ofFn d) x =
      iteratedFDeriv ℝ n f x (fun i => axis (d i)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,spatialDifferentialWord_cons,spatialDirection]
    have hn : (n : ℕ∞ω) < ((n + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.lt_succ_self _
    have he : spatialDifferentialWord f (List.ofFn (fun i => d i.succ)) =
        fun y => iteratedFDeriv ℝ n f y (fun i => axis (d i.succ)) :=
      funext (fun y => ih (hf.of_le hn.le) (fun i => d i.succ) y)
    rw [he]
    simpa only [Fin.tail_def] using ((hf.differentiable_iteratedFDeriv hn x).iteratedFDeriv_succ_apply_left'
      (m := fun i => axis (d i))).symm

theorem spatialDifferentialWord_norm_le_iteratedFDeriv {n : ℕ} {f : Space3 → V}
    (hf : ContDiff ℝ n f) (d : Fin n → Axis) (x : Space3) :
    ‖spatialDifferentialWord f (List.ofFn d) x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ := by
  rw [spatialDifferentialWord_ofFn_eq_iteratedFDeriv hf]
  simpa only [axis, EuclideanSpace.single, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one]
    using (iteratedFDeriv ℝ n f x).le_opNorm (fun i => axis (d i))

theorem cartesianMultilinear_norm_le {n : ℕ} (F : Space3 [×n]→L[ℝ] V) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ d : Fin n → Axis, ‖F (fun i => axis (d i))‖ ≤ B) :
    ‖F‖ ≤ (Fintype.card (Fin n → Axis) : ℝ) * B := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro z
  let a (i : Fin n) (j : Axis) := z i j
  have he : (fun i => ∑ j, a i j • axis j) = z := funext fun i => axis_sum (z i)
  have hnorm (i : Fin n) (j : Axis) : ‖a i j‖ ≤ ‖z i‖ := PiLp.norm_apply_le (z i) j
  have hterms (d : Fin n → Axis) : ‖F (fun i => a i (d i) • axis (d i))‖ ≤
      (∏ i, ‖z i‖) * B := by
    rw [F.map_smul_univ, norm_smul, norm_prod]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hnorm i (d i)))
      (h d) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc
    ‖F z‖ = ‖∑ d : Fin n → Axis, F (fun i => a i (d i) • axis (d i))‖ := by
      conv_lhs => rw [← he, F.map_sum]
    _ ≤ ∑ d : Fin n → Axis, ‖F (fun i => a i (d i) • axis (d i))‖ := norm_sum_le _ _
    _ ≤ ∑ _d : Fin n → Axis, (∏ i, ‖z i‖) * B :=
      Finset.sum_le_sum fun d _ => hterms d
    _ = (Fintype.card (Fin n → Axis) : ℝ) * B * ∏ i, ‖z i‖ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

end QG.Scalar.Geometry.Dirichlet
