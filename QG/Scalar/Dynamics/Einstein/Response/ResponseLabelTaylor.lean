import QG.Scalar.Dynamics.Einstein.Response.ResponseCurve
import QG.Scalar.Dynamics.Einstein.Response.ResponseLabelDerivative
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import Mathlib.Analysis.Calculus.Taylor

/-! Taylor data for weighted amplitude curves about a fixed strength. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private ampLp_real_smul weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem response_local_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {u : ℝ} (h : ContDiffAt ℝ 3 f u) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖f (u + t) - (f u + t • iteratedDeriv 1 f u + t^2 • ((1/2 : ℝ) • iteratedDeriv 2 f u))‖ ≤
        C * |t|^3 := by
  let K := ‖iteratedDeriv 3 f u‖ + 1
  have hK : 0 ≤ K := add_nonneg (norm_nonneg _) zero_le_one
  have hCont : ContinuousAt (fun s => ‖iteratedDeriv 3 f s‖) u := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    exact ((h.continuousAt_iteratedFDeriv (k := 3) (by norm_num)).eval continuousAt_const).norm
  have hThird : ∀ᶠ s in 𝓝 u, ‖iteratedDeriv 3 f s‖ < K :=
    hCont.eventually_lt continuousAt_const (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp ((h.eventually (by simp)).and hThird)
  refine ⟨K / 2, div_nonneg hK (by norm_num), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rcases eq_or_ne t 0 with rfl | ht₀
  · simp
  have htAbs : |t| < δ := by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
  have hSegment (s : ℝ) (hs : s ∈ uIcc u (u+t)) :
      ContDiffAt ℝ 3 f s ∧ ‖iteratedDeriv 3 f s‖ < K := by
    apply hBall
    rw [mem_ball, Real.dist_eq]
    apply lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hs)
    simpa only [add_sub_cancel_left] using htAbs
  have hUnique : UniqueDiffOn ℝ (uIcc u (u+t)) :=
    uniqueDiffOn_uIcc (fun he => ht₀ (by linarith))
  have hWithin (j : ℕ) (hj : j ≤ 3) (s : ℝ) (hs : s ∈ uIcc u (u+t)) :
      iteratedDerivWithin j f (uIcc u (u+t)) s = iteratedDeriv j f s :=
    iteratedDerivWithin_eq_iteratedDeriv hUnique ((hSegment s hs).1.of_le (by exact_mod_cast hj)) hs
  have hPoly : taylorWithinEval f 2 (uIcc u (u+t)) u (u+t) =
      f u + t • iteratedDeriv 1 f u + t^2 • ((1/2 : ℝ) • iteratedDeriv 2 f u) := by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval,
      hWithin 1 (by decide) u left_mem_uIcc, hWithin 2 (by decide) u left_mem_uIcc]
    norm_num [smul_smul, mul_comm]
  rw [← hPoly, taylor_integral_remainder (n := 2) (fun s hs => (hSegment s hs).1.contDiffWithinAt)]
  have hInt : ‖∫ s in u..u+t, ((u+t-s)^2 / 2) • iteratedDerivWithin 3 f (uIcc u (u+t)) s‖ ≤
      (|t|^2 / 2 * K) * |u+t-u| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    have hs' := uIoc_subset_uIcc hs
    have hDist : |u+t-s| ≤ |t| := by
      simpa only [add_sub_cancel_left] using abs_sub_right_of_mem_uIcc hs'
    rw [hWithin 3 le_rfl s hs', norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hDist 2)
      (by norm_num)) (hSegment s hs').2.le (norm_nonneg _) (by positivity)
  rw [Nat.factorial_two, Nat.cast_ofNat]
  exact hInt.trans_eq (by rw [add_sub_cancel_left]; ring)

/-- The same linear and quadratic amplitudes give a locally bounded cubic
remainder in every fixed weighted norm. -/
theorem response_label_taylor {x : ℝ → Amp} {u : ℝ}
    (h : ∀ᶠ t in 𝓝 u, Amplitude (x t) ∧ ∀ m, Amplitude (weightAmp (labelWeight m) (x t)))
    (hs : ∀ m, ContDiffAt ℝ 3 (fun t => responseLabel m (x t)) u) :
    ∃ (d e : Amp) (r : ℝ → Amp),
      (Amplitude d ∧ ∀ m, Amplitude (weightAmp (labelWeight m) d) ∧
        responseLabel m d = iteratedDeriv 1 (fun t => responseLabel m (x t)) u) ∧
      (Amplitude e ∧ ∀ m, Amplitude (weightAmp (labelWeight m) e) ∧
        responseLabel m e = (1/2 : ℝ) • iteratedDeriv 2 (fun t => responseLabel m (x t)) u) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (r t) ∧ (∀ j, Amplitude (weightAmp (labelWeight j) (r t))) ∧
        x (u+t) =ᵐ[volume] x u + t • d + t^2 • e + t^3 • r t) ∧
      ∀ j, ∃ C ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), normAmp (weightAmp (labelWeight j) (r t)) ≤ C := by
  obtain ⟨d, hd, hD⟩ := response_label_derivative h hs (k := 1) (by decide)
  obtain ⟨v, hv, hV⟩ := response_label_derivative h hs (k := 2) (by decide)
  let e := (1/2 : ℝ) • v
  have he : Amplitude e := line_valid hv _
  have hE (m : ℕ) : Amplitude (weightAmp (labelWeight m) e) ∧
      responseLabel m e = (1/2 : ℝ) • iteratedDeriv 2 (fun t => responseLabel m (x t)) u := by
    unfold responseLabel e
    rw [weightAmp_real_smul, ampLp_real_smul (hV m).1, (hV m).2]
    exact ⟨line_valid (hV m).1 _, rfl⟩
  let p (t : ℝ) := x u + t • d + t^2 • e
  let r (t : ℝ) := (t^3)⁻¹ • (x (u+t) - p t)
  have hBase := h.self_of_nhds
  have hPoly (t : ℝ) : Amplitude (p t) ∧ ∀ m, Amplitude (weightAmp (labelWeight m) (p t)) := by
    refine ⟨amplitude_add (amplitude_add hBase.1 (line_valid hd _)) (line_valid he _), fun m => ?_⟩
    simp only [p, weighted_amp_add, weightAmp_real_smul]
    exact amplitude_add (amplitude_add (hBase.2 m) (line_valid (hD m).1 _)) (line_valid (hE m).1 _)
  have hShift : Tendsto (fun t : ℝ => u+t) (𝓝 (0 : ℝ)) (𝓝 u) := by
    simpa only [add_zero] using
      (show Tendsto (fun t : ℝ => u+t) (𝓝 (0 : ℝ)) (𝓝 (u+0)) from
        continuousAt_const.add continuousAt_id)
  have hNear := hShift.eventually h
  have hDiff : ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (x (u+t) - p t) ∧
      ∀ m, Amplitude (weightAmp (labelWeight m) (x (u+t) - p t)) := by
    filter_upwards [hNear] with t ht
    refine ⟨amplitude_sub ht.1 (hPoly t).1, fun m => ?_⟩
    rw [weightAmp_sub]
    exact amplitude_sub (ht.2 m) ((hPoly t).2 m)
  refine ⟨d, e, r, ⟨hd, hD⟩, ⟨he, hE⟩, ?_, ?_⟩
  · filter_upwards [hDiff] with t ht
    refine ⟨line_valid ht.1 _, fun m => ?_, EventuallyEq.of_eq ?_⟩
    · dsimp only [r]
      rw [weightAmp_real_smul]
      exact line_valid (ht.2 m) _
    · change x (u+t) = p t + t^3 • ((t^3)⁻¹ • (x (u+t) - p t))
      rcases eq_or_ne t 0 with rfl | ht₀
      · simp [p]
      · rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 ht₀), one_smul]
        abel
  · intro m
    obtain ⟨C, hC, hTaylor⟩ := response_local_taylor (hs m)
    refine ⟨C, hC, ?_⟩
    filter_upwards [hNear, hDiff, hTaylor] with t ht hDiff hTaylor
    have hRead : responseLabel m (p t) = responseLabel m (x u) +
        t • iteratedDeriv 1 (fun s => responseLabel m (x s)) u +
        t^2 • ((1/2 : ℝ) • iteratedDeriv 2 (fun s => responseLabel m (x s)) u) := by
      simp only [responseLabel, p, weighted_amp_add, weightAmp_real_smul]
      have hQuadratic := (hE m).2
      unfold responseLabel at hQuadratic
      rw [ampLp_add (amplitude_add (hBase.2 m) (line_valid (hD m).1 _)) (line_valid (hE m).1 _),
        ampLp_add (hBase.2 m) (line_valid (hD m).1 _),
        ampLp_real_smul (hD m).1, ampLp_real_smul (hE m).1, (hD m).2, hQuadratic]
    have hBound : normAmp (weightAmp (labelWeight m) (x (u+t) - p t)) ≤ C * |t|^3 := by
      rw [← ampLp_norm (hDiff.2 m), weightAmp_sub, ampLp_sub (ht.2 m) ((hPoly t).2 m)]
      change ‖responseLabel m (x (u+t)) - responseLabel m (p t)‖ ≤ _
      rw [hRead]
      exact hTaylor
    dsimp only [r]
    rw [weightAmp_real_smul, normAmp_real_smul _ (hDiff.2 m), abs_inv, abs_pow]
    rcases eq_or_ne t 0 with rfl | ht₀
    · simpa using hC
    · calc
        _ ≤ (|t|^3)⁻¹ * (C * |t|^3) := mul_le_mul_of_nonneg_left hBound (by positivity)
        _ = C := by rw [mul_comm C, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 (abs_ne_zero.mpr ht₀)), one_mul]

end QG.Scalar.Dynamics.Einstein
