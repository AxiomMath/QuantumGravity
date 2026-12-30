import QG.Scalar.Geometry.Dirichlet.AuxSobolev

/-! Homogeneous spatial bound for an L⁶ field and its finite
differences, using first and second derivatives in Lebesgue L². -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

private theorem lpNorm_ball_four_of_six {f : Function3} (hf : MemLp f 6 volume) (x : Space3) :
    lpNorm f 4 (volume.restrict (ball x 1)) ≤
      (volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ)).toReal * lpNorm f 6 volume := by
  let μ := volume.restrict (ball x 1)
  have hμ : μ univ = volume (ball (0 : Space3) 1) := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 4) (q := 6) (μ := μ)
    (by norm_num) hf.aestronglyMeasurable.restrict
  have he : eLpNorm f 4 μ ≤ eLpNorm f 6 volume * volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ) := by
    simp only [hμ, ENNReal.toReal_ofNat, show 1 / (4 : ℝ) - 1 / 6 = 1 / 12 by norm_num] at h
    refine h.trans ?_
    gcongr
    exact Measure.restrict_le_self
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne).ne) he

/-- A uniform bound in physical Euclidean space from the spatial
Lebesgue L² norms of the gradient and Hessian of an L⁶ C² field. -/
theorem norm_le_homogeneous_spatial_jets :
    ∃ K > (0 : ℝ), ∀ (f : Function3),
      ContDiff ℝ 2 f → MemLp f 6 volume →
      (∀ i, MemLp (partialD f i) 2 volume) →
      (∀ i j, MemLp (partialD (partialD f i) j) 2 volume) →
      ∀ x, ‖f x‖ ≤ K * ((∑ i, lpNorm (partialD f i) 2 volume) +
        ∑ i, ∑ j, lpNorm (partialD (partialD f i) j) 2 volume) := by
  obtain ⟨M, hM, hMorrey⟩ := exists_morrey_ball_constant
  let V := (volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ)).toReal
  let S := compactSobolevConstant
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hS : 0 ≤ S := compactSobolevConstant_nonneg
  refine ⟨1 + M*V*S, by positivity, fun f hf hmem hg hh x => ?_⟩
  have h₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have h₆ := sobolev_l6_of_memLp h₁ hg (Or.inr hmem)
  have hG (i : Axis) := sobolev_l6_of_memLp (partialD_smooth (m := 1) hf i) (hh i) (Or.inl (hg i))
  have h₀ := hMorrey f h₁ x 1 zero_lt_one
  simp only [Real.one_rpow, one_mul, toReal_eLpNorm] at h₀
  have hF := (lpNorm_ball_four_of_six h₆.1 x).trans (mul_le_mul_of_nonneg_left h₆.2 hV)
  have hD (i : Axis) := (lpNorm_ball_four_of_six (hG i).1 x).trans
    (mul_le_mul_of_nonneg_left (hG i).2 hV)
  apply h₀.trans
  refine (mul_le_mul_of_nonneg_left (add_le_add hF (Finset.sum_le_sum fun i _ => hD i)) hM.le).trans ?_
  simp only [← Finset.mul_sum]
  have hg₀ : 0 ≤ ∑ i : Axis, lpNorm (partialD f i) 2 volume :=
    Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hh₀ : 0 ≤ ∑ i : Axis, ∑ j : Axis, lpNorm (partialD (partialD f i) j) 2 volume :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  nlinarith


end QG.Scalar.Geometry.Dirichlet
