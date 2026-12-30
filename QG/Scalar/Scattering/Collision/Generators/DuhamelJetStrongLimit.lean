import Mathlib.Analysis.Calculus.MeanValue

/-! Strong convergence of differentiated count truncations identifies
successive derivatives of the realized signed orbit. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_duhamel_taylor_sub_le
    {F G H : ℝ → E} {x y C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ z ∈ uIcc x y, HasDerivAt F (G z) z)
    (hG : ∀ z ∈ uIcc x y, HasDerivAt G (H z) z)
    (hB : ∀ z ∈ uIcc x y, ‖H z‖ ≤ C) :
    ‖F y-F x-(y-x) • G x‖ ≤ C * ‖y-x‖^2 := by
  let K (z : ℝ) := F z-(z-x) • G x
  have hK (z : ℝ) (hz : z ∈ uIcc x y) : HasDerivAt K (G z-G x) z := by
    simpa only [K, Pi.sub_def, id_eq, one_smul] using
      (hF z hz).sub (((hasDerivAt_id z).sub_const x).smul_const (G x))
  have hL (z : ℝ) (hz : z ∈ uIcc x y) : ‖G z-G x‖ ≤ C * ‖y-x‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hG z hz).hasDerivWithinAt) hB (convex_uIcc x y) left_mem_uIcc hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    simpa only [Real.norm_eq_abs] using abs_sub_left_of_mem_uIcc hz
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hK z hz).hasDerivWithinAt) hL (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  simpa only [K, sub_self, zero_smul, sub_zero, sub_right_comm, pow_two, mul_assoc] using h

/-- It suffices to bound the next two finite-cut derivatives on one
neighborhood and pass strongly to the limit on the chosen column.
No operator-norm convergence of the count exponentials is required. -/
theorem hasDerivAt_duhamelJetStrongLimit
    (F G H : ℕ → ℝ → E) (F₀ : ℝ → E) (G₀ : E) {x r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (hF : ∀ N y, y ∈ Metric.ball x r → HasDerivAt (F N) (G N y) y)
    (hG : ∀ N y, y ∈ Metric.ball x r → HasDerivAt (G N) (H N y) y)
    (hB : ∀ N y, y ∈ Metric.ball x r → ‖H N y‖ ≤ C)
    (hF₀ : ∀ y ∈ Metric.ball x r, Tendsto (fun N => F N y) atTop (𝓝 (F₀ y)))
    (hG₀ : Tendsto (fun N => G N x) atTop (𝓝 G₀)) :
    HasDerivAt F₀ G₀ x := by
  have hTaylor (y : ℝ) (hy : y ∈ Metric.ball x r) :
      ‖F₀ y-F₀ x-(y-x) • G₀‖ ≤ C * ‖y-x‖^2 := by
    have hSeg : uIcc x y ⊆ Metric.ball x r := by
      intro z hz
      rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
      exact (abs_sub_left_of_mem_uIcc hz).trans_lt hy
    have hTaylorN (N : ℕ) : ‖F N y-F N x-(y-x) • G N x‖ ≤ C * ‖y-x‖^2 :=
      norm_duhamel_taylor_sub_le hC (fun z hz => hF N z (hSeg hz))
        (fun z hz => hG N z (hSeg hz)) (fun z hz => hB N z (hSeg hz))
    have h := ((hF₀ y hy).sub (hF₀ x (Metric.mem_ball_self hr))).sub (hG₀.const_smul (y-x))
    exact le_of_tendsto h.norm (Eventually.of_forall hTaylorN)
  refine hasDerivAt_iff_tendsto.mpr ?_
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_
    (show Tendsto (fun y : ℝ => C * ‖y-x‖) (𝓝 x) (𝓝 0) by
      have h : ContinuousAt (fun y : ℝ => C * ‖y-x‖) x := by fun_prop
      simpa only [sub_self, norm_zero, mul_zero] using h.tendsto)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  refine (mul_le_mul_of_nonneg_left (hTaylor y hy) (inv_nonneg.mpr (norm_nonneg _))).trans_eq ?_
  by_cases h : ‖y-x‖ = 0
  · simp [h]
  · field_simp

end QG.Scalar.Scattering
