import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticsWindow

/-! A derivative bound for the shut window in terms of its transition widths. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.BH (Tag M K)
open scoped Topology

namespace QG.Scalar.Barriers

private theorem smoothTransition_deriv_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C := by
  have hcont := Real.smoothTransition.contDiff.continuous_deriv_one.abs
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (α := ℝ)).exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hcont.continuousOn
  refine ⟨|deriv Real.smoothTransition x|, abs_nonneg _, fun y => ?_⟩
  by_cases hy : y ∈ Icc (0:ℝ) 1
  · exact hx hy
  · by_cases hy₀ : y < 0
    · have he : Real.smoothTransition =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [Iio_mem_nhds hy₀] with t ht
        exact Real.smoothTransition.zero_of_nonpos (mem_Iio.mp ht).le
      rw [((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq he).deriv, abs_zero]
      exact abs_nonneg _
    · have hy₁ : 1 < y := lt_of_not_ge (fun h => hy ⟨le_of_not_gt hy₀, h⟩)
      have he : Real.smoothTransition =ᶠ[𝓝 y] (fun _ => 1) := by
        filter_upwards [Ioi_mem_nhds hy₁] with t ht
        exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp ht).le
      rw [((hasDerivAt_const y (1:ℝ)).congr_of_eventuallyEq he).deriv, abs_zero]
      exact abs_nonneg _

private theorem apertureStep_deriv_eq (a b x : ℝ) :
    deriv (apertureStep a b) x = deriv Real.smoothTransition ((x-a)/(b-a)) * (1/(b-a)) := by
  have h : HasDerivAt (fun t : ℝ => (t-a)/(b-a)) (1/(b-a)) x :=
    ((hasDerivAt_id x).sub_const a).div_const _
  have hd : DifferentiableAt ℝ Real.smoothTransition ((x-a)/(b-a)) :=
    (Real.smoothTransition.contDiff.differentiable_one).differentiableAt
  exact (hd.hasDerivAt.comp x h).deriv

theorem apertureOpticsWindow_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b c d : ℝ}, a < b → c < d → ∀ x : ℝ,
      |deriv (apertureOpticsWindow a b c d) x| ≤ C/(b-a) + C/(d-c) := by
  obtain ⟨C, hC, hC'⟩ := smoothTransition_deriv_bounded
  refine ⟨C, hC, ?_⟩
  intro a b c d hab hcd x
  have hb (u v : ℝ) (huv : u < v) :
      |deriv (apertureStep u v) x| ≤ C/(v-u) := by
    rw [apertureStep_deriv_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(v-u)),
      ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (hC' _) (sub_nonneg.mpr huv.le)
  have h₁ : DifferentiableAt ℝ (apertureStep a b) x :=
    ((apertureStep_spec hab).2.1 1).differentiable_one.differentiableAt
  have h₂ : DifferentiableAt ℝ (apertureStep c d) x :=
    ((apertureStep_spec hcd).2.1 1).differentiable_one.differentiableAt
  have hD := (h₁.hasDerivAt.mul (h₂.hasDerivAt.const_sub 1)).deriv
  change deriv (apertureOpticsWindow a b c d) x = _ at hD
  rw [hD]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (show 0 ≤ apertureStep a b x from Real.smoothTransition.nonneg _),
    abs_of_nonneg (sub_nonneg.mpr (show apertureStep c d x ≤ 1 from Real.smoothTransition.le_one _))]
  exact add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (by linarith [show 0 ≤ apertureStep c d x from Real.smoothTransition.nonneg _])).trans
      (hb a b hab))
    ((mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hb c d hcd))

theorem apertureShut_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : Tag, 0 < K l → 0 < M l → ∀ p : ℝ,
      |deriv (apertureShut l) p| ≤ C * (8/(K l) + 2/((M l)^(5/2:ℝ))) := by
  obtain ⟨C, hC, h⟩ := apertureOpticsWindow_deriv_bound
  refine ⟨C, hC, ?_⟩
  intro l hK hM p
  have hQ : 0 < (M l)^(5/2:ℝ) := Real.rpow_pos_of_pos hM _
  unfold apertureShut
  refine (h (by linarith) (by linarith) p).trans_eq ?_
  rw [show K l / 4 - K l / 8 = K l / 8 by ring,
    show (M l)^(5/2:ℝ) - (M l)^(5/2:ℝ)/2 = (M l)^(5/2:ℝ)/2 by ring]
  field_simp

end QG.Scalar.Barriers
