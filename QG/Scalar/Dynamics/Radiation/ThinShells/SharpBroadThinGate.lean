import QG.Scalar.Fields.Newton.Activation.NewtonCopyLimit

/-! Derivative bounds for the controlled ordered saturation and slack gate. -/

noncomputable section

open Set
open scoped Polynomial

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields Scattering Canonical.CellRegion
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedMeasuredAngle from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
open private trialOrderedAbsCosine trialOrderedAbsDefect from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft
open private smoothTransition_deriv_bounded from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticsBound

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

/-- The first jets of the installed saturation and slack polynomials give
derivative bounds uniform in the controlled stage, with one height factor. -/
theorem broad_thin_gate (c : Constants) {a b₀ C₀ : ℝ} (ha : 0 < a) (hC₀ : 0 < C₀) :
    ∃ D ≥ (1:ℝ), ∀ {j : ℕ} {b ℓ : ℝ} {x : Realized c} {F : Profiles} {ε : ℝ}
      {hj : 3 ≤ j} {hb : 0 < b} {hbj : b ≤ (j:ℝ)^18} {hℓ : 0 < ℓ} {ps : List TrialRealTaylorTerm}
      (W : TrialOrderedGramStageData x F ha C₀ b₀ ε hj hb hbj hℓ ps), W.controls →
    ∀ {z : ℝ × ℝ × ℝ} {u : ℝ → ℝ} {p : ℝ}, ‖z‖ ≤ 16*a → |u 0| ≤ b₀*a^3 →
      HasDerivAt u p 0 →
      let h := trialOrderedHeight b
      let m := fun t => (1 - 3 * Real.exp (-(j : ℝ))) * W.saturation.eval (u t)
      let g := fun t => newtonGateValue a h W.slack z (c.mass⁻¹ ^ 3 * m t)
      |m 0| ≤ 2 ∧ g 0 ∈ Icc (0:ℝ) 1 ∧
      ∃ dm dg : ℝ, HasDerivAt m dm 0 ∧ HasDerivAt g dg 0 ∧
        |dm| ≤ D*h*|p| ∧ |dg| ≤ D*h*|p| := by
  obtain ⟨T, hT, hTransition⟩ := smoothTransition_deriv_bounded
  let M := c.mass⁻¹ ^ 3
  let K := 1 + T / a ^ 3
  let D := max 2 (2 * M * K)
  have hM : 0 ≤ M := pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD : 2 ≤ D := le_max_left _ _
  refine ⟨D, (by norm_num : (1 : ℝ) ≤ 2).trans hD, ?_⟩
  intro j b ℓ x F ε hj hb hbj hℓ ps W hW z u p hz hu hDeriv h m g
  obtain ⟨⟨hSize, _⟩, hMargin, hSlack, C, hC, hSat, _⟩ := hW
  let S := b₀ * a ^ 3
  let r := 1 - 3 * Real.exp (-(j : ℝ))
  have hS : 0 ≤ S := (abs_nonneg _).trans hu
  have huI : u 0 ∈ Icc (-S) S := abs_le.mp hu
  have hh : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hjThree : 3 ≤ (j : ℝ) := by exact_mod_cast hj
  have hExpSmall : Real.exp (-(j : ℝ)) ≤ 4⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp (j : ℝ), hjThree])
  have hr : |r| ≤ 1 := by
    dsimp only [r]
    rw [abs_of_nonneg (by linarith only [hExpSmall])]
    linarith only [Real.exp_pos (-(j : ℝ))]
  have hmSize : |m 0| ≤ 2 * S := by
    change |r * W.saturation.eval (u 0)| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans
      (hSat _ (Icc_subset_Icc (neg_le_neg hC) hC huI))
  let s (t : ℝ) := M * m t + trialOrderedLengthSymbol a h z
  have hs : |s 0| ≤ C₀ := by
    refine (abs_add_le _ _).trans ((add_le_add ?_ (newton_length_bound ha hh hz).2).trans (hMargin hC₀))
    rw [abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left hmSize hM
  have hgRange : g 0 ∈ Icc (0 : ℝ) 1 :=
    newton_slack_scalar (Real.sin_sq_add_cos_sq (trialOrderedMeasuredAngle a z))
      (trialOrderedAbsDefect h a z) (hSlack _ (abs_le.mp hs))
  have hSmall : Real.exp (-8 * (j : ℝ) ^ 4) * S ≤ 1 :=
    (mul_le_of_le_one_left hS (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg j) 4)))).trans hSize
  have hSatDeriv : |deriv W.saturation.eval (u 0)| ≤ 2 :=
    newton_saturation_deriv_bound W.saturation j hSmall (W.saturation_jets 1 (by omega)) _ huI
  have hSlackDeriv : |deriv W.slack.eval (s 0)| ≤ K * h := calc
    _ ≤ 1 + T * (h / a ^ 3) :=
      newton_slack_deriv_bound W.slack j ha hh hTransition (W.slack_jets 1 (by omega)) _ (abs_le.mp hs)
    _ ≤ h + T * (h / a ^ 3) := add_le_add hh le_rfl
    _ = K * h := by dsimp only [K]; ring
  let dm := r * (deriv W.saturation.eval (u 0) * p)
  have hm : HasDerivAt m dm 0 :=
    ((W.saturation.differentiableAt (x := u 0)).hasDerivAt.comp 0 hDeriv).const_mul r
  have hdm : |dm| ≤ 2 * |p| := by
    dsimp only [dm]
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hr).trans
      (mul_le_mul_of_nonneg_right hSatDeriv (abs_nonneg _))
  have hsDeriv : HasDerivAt s (M * dm) 0 :=
    (hm.const_mul M).add_const (trialOrderedLengthSymbol a h z)
  let k := (trialOrderedCosineSymbol a z * trialOrderedDefectSymbol a h z) ^ 2
  have hk : |k| ≤ 1 := by
    dsimp only [k]
    rw [abs_pow, abs_mul]
    exact (pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (abs_nonneg _)
      (trialOrderedAbsCosine a z)).trans (trialOrderedAbsDefect h a z)) 2).trans_eq (one_pow 2)
  let dg := k * (deriv W.slack.eval (s 0) * (M * dm))
  have hg : HasDerivAt g dg 0 := by
    have hgEq : g = fun t => trialOrderedSineSymbol a z ^ 2 + k * W.slack.eval (s t) := by
      funext t
      dsimp only [g, newtonGateValue, k, s, M]
      ring
    rw [hgEq]
    exact (((W.slack.differentiableAt (x := s 0)).hasDerivAt.comp 0 hsDeriv).const_mul k).const_add _
  have hdg : |dg| ≤ (2 * M * K) * h * |p| := calc
    |dg| ≤ |deriv W.slack.eval (s 0)| * (M * |dm|) := by
      dsimp only [dg]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hM]
      exact mul_le_of_le_one_left (by positivity) hk
    _ ≤ (K * h) * (M * (2 * |p|)) :=
      mul_le_mul hSlackDeriv (mul_le_mul_of_nonneg_left hdm hM) (by positivity)
        (mul_nonneg hK (zero_le_one.trans hh))
    _ = _ := by ring
  have h₁ : 2 ≤ D * h := hD.trans (le_mul_of_one_le_right (by linarith only [hD]) hh)
  refine ⟨hmSize.trans (by linarith only [hSize]), hgRange, dm, dg, hm, hg, ?_, ?_⟩
  · exact hdm.trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
  · exact hdg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hh)) (abs_nonneg _))

end QG.Scalar.Dynamics.Radiation
