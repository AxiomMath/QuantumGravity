import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Scattering

/-- An even scale with a quadratic zero-scale section gives a uniform quadratic
bound on the diagonal for compact sets of parameters. -/
theorem even_quadratic_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (f : E → ℝ → ℝ → ℂ)
    (hf : ContDiff ℝ ∞ (fun x : E × ℝ × ℝ => f x.1 x.2.1 x.2.2))
    (he : ∀ p x z, f p (-x) z = f p x z)
    (hz : ∀ p z, f p 0 z = (z ^ 2 : ℝ) • f p 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f p x x‖ ≤ C * x ^ 2 := by
  let F (q : E × ℝ × ℝ) := f q.1 q.2.1 q.2.2
  let e : E × ℝ × ℝ := (0, 1, 0)
  let D (q : E × ℝ × ℝ) := fderiv ℝ F q e
  let D₂ (q : E × ℝ × ℝ) := fderiv ℝ D q e
  have hD : ContDiff ℝ 1 D :=
    (hf.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hD₂ : Continuous D₂ :=
    (hD.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hline (p : E) (x z : ℝ) :
      HasDerivAt (fun y : ℝ => (p, y, z)) e x :=
    (hasDerivAt_const x p).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x z))
  have hfirst (p : E) (x z : ℝ) : HasDerivAt (fun y => f p y z) (D (p, x, z)) x := by
    have hF : DifferentiableAt ℝ F (p, x, z) := hf.differentiable (by simp) _
    exact hF.hasFDerivAt.comp_hasDerivAt x (hline p x z)
  have hsecond (p : E) (x z : ℝ) :
      HasDerivAt (fun y => D (p, y, z)) (D₂ (p, x, z)) x := by
    have hd : DifferentiableAt ℝ D (p, x, z) := hD.differentiable (by norm_num) _
    exact hd.hasFDerivAt.comp_hasDerivAt x (hline p x z)
  have hD₀ (p : E) (z : ℝ) : D (p, 0, z) = 0 := by
    have hpos := hfirst p 0 z
    have hnegLine : HasDerivAt (fun y : ℝ => -y) (-1) 0 := (hasDerivAt_id' 0).neg
    have hneg : HasDerivAt (fun y => f p y z) (-D (p, 0, z)) 0 := by
      simpa only [Function.comp_def, he, neg_smul, one_smul] using
        hpos.scomp_of_eq 0 hnegLine (neg_zero.symm)
    exact CharZero.eq_neg_self_iff.mp (hpos.unique hneg)
  obtain ⟨M₀, hM₀⟩ := (hK.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
    (s := K ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) hD₂.continuousOn
  have hsection : Continuous (fun p : E => f p 0 1) :=
    hf.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hsection.continuousOn
  let M := max 0 M₀
  let B := max 0 B₀
  refine ⟨M + B, add_nonneg (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro p hp x hx
  have hderivBound (y : ℝ) (hy : y ∈ Icc 0 x) : ‖D (p, y, x)‖ ≤ M * x := by
    have hle := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1) (C := M)
      (fun s _ => (hsecond p s x).hasDerivWithinAt)
      (fun s hs => (hM₀ (p, s, x) ⟨hp, Ico_subset_Icc_self hs, hx⟩).trans (le_max_right _ _))
      y (show y ∈ Icc (0 : ℝ) 1 from ⟨hy.1, hy.2.trans hx.2⟩)
    rw [hD₀, sub_zero, sub_zero] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hy.2 (le_max_left _ _))
  have hdiff : ‖f p x x - f p 0 x‖ ≤ M * x ^ 2 := by
    have hle := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := x)
      (fun y _ => (hfirst p y x).hasDerivWithinAt)
      (fun y hy => hderivBound y (Ico_subset_Icc_self hy)) x ⟨hx.1, le_rfl⟩
    simpa only [sub_zero, mul_assoc, pow_two] using hle
  have hbase : ‖f p 0 x‖ ≤ B * x ^ 2 := by
    rw [hz, norm_smul, Real.norm_of_nonneg (sq_nonneg x), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB₀ p hp).trans (le_max_right _ _)) (sq_nonneg x)
  calc
    ‖f p x x‖ = ‖f p x x - f p 0 x + f p 0 x‖ := by rw [sub_add_cancel]
    _ ≤ ‖f p x x - f p 0 x‖ + ‖f p 0 x‖ := norm_add_le _ _
    _ ≤ (M + B) * x ^ 2 := by rw [add_mul]; exact add_le_add hdiff hbase

end QG.Scalar.Scattering
