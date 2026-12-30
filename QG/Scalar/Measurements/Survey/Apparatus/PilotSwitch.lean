import QG.Scalar.Measurements.Survey.Apparatus.SlotProfile

/-! A shared smooth pilot enable with the two certified tolerance faces
and a uniform scaled slew bound for the common controller. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel.Lab

private def switchShape (u : ℝ) : ℝ :=
  Real.smoothTransition ((0.011 ^ 2 - u ^ 2) / (0.011 ^ 2 - 0.01 ^ 2))

private theorem switchShape_smooth {k : ℕ∞} : ContDiff ℝ k switchShape := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

private theorem switchShape_inner {u : ℝ} (hu : |u| ≤ 0.01) : switchShape u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.011 ^ 2 - 0.01 ^ 2)).mpr
  nlinarith [sq_abs u, (sq_le_sq₀ (abs_nonneg u) (by norm_num)).mpr hu]

private theorem switchShape_outer {u : ℝ} (hu : 0.011 ≤ |u|) : switchShape u = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  nlinarith [sq_abs u, (sq_le_sq₀ (by norm_num) (abs_nonneg u)).mpr hu]

def pilotSwitch (enabled : Bool) (t d u : ℝ) : ℝ :=
  if enabled then switchShape ((u - t) / d) else 0

theorem pilotSwitch_valid (enabled : Bool) (t : ℝ) {d : ℝ} (hd : 0 < d) :
    switchAt enabled t d (pilotSwitch enabled t d) := by
  cases enabled with
  | false =>
    have he : pilotSwitch false t d = fun _ => (0 : ℝ) := rfl
    rw [he]
    exact ⟨fun _ => contDiff_const, fun _ => by simp⟩
  | true =>
    refine ⟨fun k => switchShape_smooth.comp ((contDiff_id.sub contDiff_const).div_const _), ?_⟩
    intro a
    simp only [pilotSwitch, ite_true]
    refine ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
    · intro _ hin
      apply switchShape_inner
      rw [abs_div, abs_of_pos hd]
      exact (div_le_iff₀ hd).mpr hin
    · intro hout
      rcases hout with hout | hout
      · cases hout
      · apply switchShape_outer
        rw [abs_div, abs_of_pos hd]
        exact (le_div_iff₀ hd).mpr hout

private theorem switchShape_deriv_bound : ∃ B > (0 : ℝ), ∀ u, |deriv switchShape u| ≤ B := by
  have hc := (switchShape_smooth (k := 1)).continuous_deriv (by norm_num)
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max b 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
  · exact (hb u hu).trans (le_max_left _ _)
  · have hout : 1 < |u| := by
      apply lt_of_not_ge
      intro h
      exact hu (abs_le.mp h)
    have hn : ∀ᶠ v in 𝓝 u, 0.011 < |v| :=
      continuousAt_const.eventually_lt continuous_abs.continuousAt (by linarith)
    have he : switchShape =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
      hn.mono fun _ hv => switchShape_outer hv.le
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact le_trans (by norm_num) (le_max_right _ _)

theorem pilotSwitch_scaled_slew :
    ∃ C > (0 : ℝ), ∀ enabled t u S n, 0 < S → 0 < n →
      |S * deriv (pilotSwitch enabled t (cell S n)) u| ≤ C * (n : ℝ) := by
  obtain ⟨B, hB, hbound⟩ := switchShape_deriv_bound
  refine ⟨10 * B, by positivity, ?_⟩
  intro enabled t u S n hS hn
  have hd : 0 < cell S n := by unfold cell link; positivity
  cases enabled with
  | false =>
    change |S * deriv (fun _ : ℝ => (0 : ℝ)) u| ≤ _
    rw [deriv_const, mul_zero, abs_zero]
    positivity
  | true =>
    have haff : HasDerivAt (fun a : ℝ => (a - t) / cell S n) (1 / cell S n) u :=
      ((hasDerivAt_id u).sub_const t).div_const _
    have hdiff := (switchShape_smooth (k := 1)).differentiable (by norm_num)
    have he := (hdiff ((u - t) / cell S n)).hasDerivAt.comp u haff
    have hder : deriv (pilotSwitch true t (cell S n)) u =
        deriv switchShape ((u - t) / cell S n) * (1 / cell S n) := by
      exact he.deriv
    rw [hder, abs_mul, abs_mul, abs_of_pos hS, abs_of_pos (by positivity : 0 < 1 / cell S n)]
    have hscale : S * (1 / cell S n) = 10 * (n : ℝ) := by
      unfold cell link
      field_simp [hS.ne', show (n : ℝ) ≠ 0 by positivity]
    calc
      _ = (S * (1 / cell S n)) * |deriv switchShape ((u - t) / cell S n)| := by ring
      _ ≤ _ := by
        rw [hscale, show 10 * B * (n : ℝ) = (10 * (n : ℝ)) * B by ring]
        exact mul_le_mul_of_nonneg_left (hbound _) (by positivity)

end QG.Scalar.Laboratory
