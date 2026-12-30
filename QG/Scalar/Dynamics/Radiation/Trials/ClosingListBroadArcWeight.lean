import QG.Scalar.Laboratory.Newton.Shear.NewtonWeightedIncrements

/-! Weighted increments on a signed arc from ordinary amplitude derivatives. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private pointMul pointMul_sub pointMul_real_smul pointMul_apply_bound amp_real_smul
  ampLp_real_smul from QG.Scalar.Fields.Operators.Infrared
open private weighted_amp_mono amplitude_of_capped_weights from QG.Scalar.Laboratory.Newton.Shear.NewtonWeightedIncrements

set_option autoImplicit false

/-- A bounded pointwise multiplier transports the ordinary amplitude derivative. -/
private theorem pointMul_hasDerivAt {F : ℝ → Amp} {s : ℝ} {v : Amp}
    (hF : ∀ t, Amplitude (F t)) (hv : Amplitude v)
    (hd : HasDerivAt (fun t => ampLp (F t)) (ampLp v) s)
    {a : Space3 → ℂ} (ha : Measurable a) {C : ℝ} (hC : ∀ k, ‖a k‖ ≤ C) :
    HasDerivAt (fun t => ampLp (pointMul a (F t))) (ampLp (pointMul a v)) s := by
  let q (t : ℝ) := t⁻¹ • (F (s + t) - F s)
  have hq (t : ℝ) : Amplitude (q t) := by
    dsimp only [q]
    rw [← amp_real_smul]
    exact amplitude_smul _ (amplitude_sub (hF _) (hF s))
  have hSlope : Tendsto (fun t => ampLp (q t)) (𝓝[≠] 0) (𝓝 (ampLp v)) := by
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr' (Eventually.of_forall fun t => ?_)
    change t⁻¹ • (ampLp (F (s + t)) - ampLp (F s)) = ampLp (q t)
    dsimp only [q]
    rw [ampLp_real_smul _ (amplitude_sub (hF _) (hF s)), ampLp_sub (hF _) (hF s)]
  have hValid {f : Amp} (hf : Amplitude f) : Amplitude (pointMul a f) :=
    (pointMul_apply_bound hf ha hC).1
  have hWeighted : Tendsto (fun t => ampLp (pointMul a (q t))) (𝓝[≠] 0)
      (𝓝 (ampLp (pointMul a v))) := by
    rw [tendsto_iff_dist_tendsto_zero] at hSlope ⊢
    have hLimit := (tendsto_const_nhds (x := C)).mul hSlope
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun t => ?_) (by simpa only [mul_zero] using hLimit)
    rw [dist_eq_norm, ← ampLp_sub (hValid (hq t)) (hValid hv), ← pointMul_sub,
      ampLp_norm (hValid (amplitude_sub (hq t) hv))]
    rw [dist_eq_norm, ← ampLp_sub (hq t) hv, ampLp_norm (amplitude_sub (hq t) hv)]
    exact (pointMul_apply_bound (amplitude_sub (hq t) hv) ha hC).2
  refine hasDerivAt_iff_tendsto_slope_zero.mpr
    (hWeighted.congr' (Eventually.of_forall fun t => ?_))
  change ampLp (pointMul a (t⁻¹ • (F (s + t) - F s))) =
    t⁻¹ • (ampLp (pointMul a (F (s + t))) - ampLp (pointMul a (F s)))
  rw [pointMul_real_smul, pointMul_sub,
    ampLp_real_smul _ (amplitude_sub (hValid (hF _)) (hValid (hF s))),
    ampLp_sub (hValid (hF _)) (hValid (hF s))]

/-- Integrating the weighted velocity bound on the signed segment controls the
weighted amplitude of the endpoint increment. -/
theorem broad_arc_weight {T : ℝ} {F g : ℝ → Amp} (hF : ∀ s, Amplitude (F s))
    (hg : ∀ s ∈ uIcc (0 : ℝ) T, Amplitude (g s))
    (hd : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt (fun r => ampLp (F r)) (ampLp (g s)) s)
    {w : Space3 → ℝ} (hw : Measurable w) (hw₀ : ∀ k, 0 ≤ w k) {K : ℝ}
    (hB : ∀ s ∈ uIcc (0 : ℝ) T, Amplitude (weightAmp w (g s)) ∧ normAmp (weightAmp w (g s)) ≤ K) :
    Amplitude (weightAmp w (F T - F 0)) ∧ normAmp (weightAmp w (F T - F 0)) ≤ K * |T| := by
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans (hB 0 left_mem_uIcc).2
  apply amplitude_of_capped_weights hw (amplitude_sub (hF T) (hF 0))
    (mul_nonneg hK (abs_nonneg T))
  intro N
  let c (k : Space3) := min (N : ℝ) (w k)
  let a (k : Space3) : ℂ := (c k : ℂ)
  have hc : Measurable c := measurable_const.min hw
  have hc₀ (k : Space3) : 0 ≤ c k := le_min (Nat.cast_nonneg _) (hw₀ k)
  have ha : Measurable a := Complex.continuous_ofReal.measurable.comp hc
  have haN (k : Space3) : ‖a k‖ ≤ (N : ℝ) := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc₀ k)]
    exact min_le_left _ _
  have hValid {f : Amp} (hf : Amplitude f) : Amplitude (pointMul a f) :=
    (pointMul_apply_bound hf ha haN).1
  have hVel (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) T) : ‖ampLp (pointMul a (g s))‖ ≤ K := by
    have hle (k : Space3) : |c k| ≤ |w k| := by
      rw [abs_of_nonneg (hc₀ k), abs_of_nonneg (hw₀ k)]
      exact min_le_right _ _
    obtain ⟨hAmp, hNorm⟩ := weighted_amp_mono (hg s hs) hc (hB s hs).1 hle
    change ‖ampLp (weightAmp c (g s))‖ ≤ K
    rw [ampLp_norm hAmp]
    exact hNorm.trans (hB s hs).2
  have hStep := (convex_uIcc (𝕜 := ℝ) 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (pointMul_hasDerivAt hF (hg s hs) (hd s hs) ha haN).hasDerivWithinAt)
    hVel left_mem_uIcc right_mem_uIcc
  have hCap := hValid (amplitude_sub (hF T) (hF 0))
  rw [← ampLp_sub (hValid (hF T)) (hValid (hF 0)), ← pointMul_sub, ampLp_norm hCap,
    sub_zero, Real.norm_eq_abs] at hStep
  exact ⟨hCap, hStep⟩

end QG.Scalar.Dynamics.Radiation
