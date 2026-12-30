import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Geometry.Flow.AmplitudeCurve

/-! Norm and drift bounds for a signed amplitude path with an imaginary diagonal. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Laboratory (newton_energy_label)
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem opening_normAmp_real_smul (a : ℝ) {v : Amp} (hv : Amplitude v) :
    normAmp (a • v) = |a| * normAmp v := by
  rw [← ampLp_norm (line_valid hv a), ampLp_real_smul hv, norm_smul,
    Real.norm_eq_abs, ampLp_norm hv]

private theorem opening_scaled_diagonal (w : Space3 → ℝ) {L : ℝ} (hL : 0 < L)
    {f g u : Amp} {r : Space3 → ℝ}
    (h : ∀ᵐ k ∂volume, g k = u k + Complex.I • ((r k : ℂ) • f k)) :
    ∀ᵐ k ∂volume, weightAmp w g k = weightAmp w u k +
      Complex.I • (((r k / L : ℝ) : ℂ) • weightAmp w (L • f) k) := by
  filter_upwards [h] with k hk
  funext j
  simp only [weightAmp, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_div, hk]
  field_simp [show (L : ℂ) ≠ 0 by exact_mod_cast hL.ne']

/-- The order-`m` norm grows by at most a factor of two when the forcing
is bounded by one half of the current scaled norm. -/
theorem opening_weighted_growth (m : ℕ) {L : ℝ} (hL : 0 < L) {f g u : ℝ → Amp}
    (hf : ∀ s, Amplitude (weightAmp (labelWeight m) (f s)))
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (weightAmp (labelWeight m) (g s)))
    (hu : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (weightAmp (labelWeight m) (u s)))
    (hd : ∀ s ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun q => ampLp (weightAmp (labelWeight m) (L • f q)))
      (ampLp (weightAmp (labelWeight m) (g s))) s)
    (hDiag : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ r : Space3 → ℝ,
      ∀ᵐ k ∂volume, g s k = u s k + Complex.I • ((r k : ℂ) • f s k))
    (hSize : ∀ s ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight m) (u s)) ≤
      L * (1 / 2) * normAmp (weightAmp (labelWeight m) (f s))) :
    ∀ t ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (labelWeight m) (f t)) ≤ 2 * normAmp (weightAmp (labelWeight m) (f 0)) := by
  let W := weightAmp (labelWeight m)
  let F (s : ℝ) := W (L • f s)
  let P (s : ℝ) := normAmp (W (f s))
  have hF (s : ℝ) : Amplitude (F s) := by
    dsimp only [F, W]
    rw [weightAmp_real_smul]
    exact line_valid (hf s) _
  have hScale (s : ℝ) : normAmp (F s) = L * P s := by
    dsimp only [F, P, W]
    rw [weightAmp_real_smul, opening_normAmp_real_smul _ (hf s), abs_of_pos hL]
  have hCont : ContinuousOn P (Icc (-1 : ℝ) 1) := by
    have hLp : ContinuousOn (fun s => ampLp (F s)) (Icc (-1 : ℝ) 1) :=
      fun s hs => (hd s hs).continuousAt.continuousWithinAt
    refine (hLp.norm.const_mul L⁻¹).congr fun s _ => ?_
    change P s = L⁻¹ * ‖ampLp (F s)‖
    rw [ampLp_norm (hF s), hScale, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  have hZero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨p, hp, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hZero⟩ hCont
  let A := L * (1/2) * P p
  have hA : 0 ≤ A := by dsimp only [A]; positivity [Real.sqrt_nonneg ((pairAmp (W (f p)) (W (f p))).re)]
  have hGrowth := opening_interval_motion (S := univ) MeasurableSet.univ hF (abs_le.mpr hp) hA ?_
  · simp only [indicator_univ, hScale] at hGrowth
    have hBound : P p ≤ 2 * P 0 := by
      apply le_of_mul_le_mul_left _ hL
      dsimp only [A] at hGrowth
      linarith only [hGrowth]
    exact fun t ht => (hMax ht).trans hBound
  · intro s hs
    have hs' := uIcc_subset_Icc hZero hp hs
    obtain ⟨r, hr⟩ := hDiag s hs'
    refine ⟨W (g s), W (u s), hg s hs', hu s hs', hd s hs',
      ⟨fun k => r k / L, opening_scaled_diagonal (labelWeight m) hL hr⟩, ?_⟩
    rw [indicator_univ]
    exact (hSize s hs').trans (mul_le_mul_of_nonneg_left (hMax hs') (by positivity))

/-- A bound on the full order-`m` velocity pays the order-`m` drift
with the initial norm at order `m+2`. -/
theorem opening_weighted_drift (m : ℕ) {L ε : ℝ} (hL : 0 < L) {f g : ℝ → Amp}
    (hf : ∀ s, Amplitude (weightAmp (labelWeight m) (f s)))
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (weightAmp (labelWeight m) (g s)))
    (hd : ∀ s ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun q => ampLp (weightAmp (labelWeight m) (L • f q)))
      (ampLp (weightAmp (labelWeight m) (g s))) s)
    (hGrowth : ∀ s ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight (m + 2)) (f s)) ≤
      2 * normAmp (weightAmp (labelWeight (m + 2)) (f 0)))
    (hSize : ∀ s ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight m) (g s)) ≤
      L * ε * normAmp (weightAmp (labelWeight (m + 2)) (f s))) :
    ∀ t ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight m) (f t - f 0)) ≤
      2 * ε * normAmp (weightAmp (labelWeight (m + 2)) (f 0)) := by
  let F (s : ℝ) := ampLp (weightAmp (labelWeight m) (L • f s))
  let P (s : ℝ) := normAmp (weightAmp (labelWeight (m + 2)) (f s))
  have hZero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hRate (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : ‖deriv F s‖ ≤ L * (2 * ε * P 0) := by
    rw [(hd s hs).deriv, ampLp_norm (hg s hs)]
    by_cases he : 0 ≤ ε
    · exact ((hSize s hs).trans (mul_le_mul_of_nonneg_left (hGrowth s hs) (mul_nonneg hL.le he)))
        |>.trans_eq (by dsimp only [P]; ring)
    · have hP₀ : P 0 = 0 := by
        apply le_antisymm _ (Real.sqrt_nonneg _)
        exact le_of_not_gt fun h => (not_lt_of_ge ((Real.sqrt_nonneg _).trans (hSize 0 hZero)))
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hL (lt_of_not_ge he)) h)
      have hPs : P s = 0 := by
        have h := hGrowth s hs
        change P s ≤ 2 * P 0 at h
        rw [hP₀, mul_zero] at h
        exact le_antisymm h (Real.sqrt_nonneg _)
      have h := hSize s hs
      change _ ≤ L * ε * P s at h
      simpa only [hPs, hP₀, mul_zero] using h
  intro t ht
  have hDiff (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : DifferentiableAt ℝ F s :=
    (hd s hs).differentiableAt
  have hMean := Convex.norm_image_sub_le_of_norm_deriv_le
    hDiff hRate (convex_Icc (-1 : ℝ) 1) hZero ht
  have hNonneg := (norm_nonneg _).trans (hRate 0 hZero)
  have hTime : ‖t - 0‖ ≤ 1 := by simpa only [sub_zero, Real.norm_eq_abs] using (abs_le.mpr ht)
  have hDelta := hMean.trans (mul_le_of_le_one_right hNonneg hTime)
  have hF (s : ℝ) : F s = L • ampLp (weightAmp (labelWeight m) (f s)) := by
    dsimp only [F]
    rw [weightAmp_real_smul, ampLp_real_smul (hf s)]
  rw [hF t, hF 0, ← smul_sub, norm_smul, Real.norm_of_nonneg hL.le,
    ← ampLp_sub (hf t) (hf 0), ampLp_norm (amplitude_sub (hf t) (hf 0)), ← weightAmp_sub] at hDelta
  exact le_of_mul_le_mul_left hDelta hL

private theorem opening_energy_weight (c : Constants) (v : Amp) :
    weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖)) v = toEnergy c v := rfl

private theorem opening_energy_budget (c : Constants) {v : Amp} (hv : Amplitude v)
    (hw : Amplitude (weightAmp (labelWeight 1) v)) :
    Amplitude (toEnergy c v) ∧ normAmp (toEnergy c v) ≤
      Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 1) v) := by
  simpa only [X, xNorm, xWeight_zero_eq, zero_add] using newton_energy_label c 0 hv hw

private theorem opening_weighted_remainder (w : Space3 → ℝ) {f : ℝ → Amp} {g : Amp} {s q : ℝ}
    (hf : ∀ t, Amplitude (weightAmp w (f t))) (hg : Amplitude (weightAmp w g)) :
    ampLp (weightAmp w (f q - f s - (q-s) • g)) =
      ampLp (weightAmp w (f q)) - ampLp (weightAmp w (f s)) - (q-s) • ampLp (weightAmp w g) := by
  rw [weightAmp_sub, weightAmp_sub, weightAmp_real_smul,
    ampLp_sub (amplitude_sub (hf q) (hf s)) (line_valid hg _), ampLp_sub (hf q) (hf s), ampLp_real_smul hg]

private theorem opening_energy_deriv (c : Constants) {f : ℝ → Amp} {g : Amp} {s : ℝ}
    (hf : ∀ t, Amplitude (f t)) (hw : ∀ t, Amplitude (weightAmp (labelWeight 1) (f t)))
    (hg : Amplitude g) (hgw : Amplitude (weightAmp (labelWeight 1) g))
    (hd : HasDerivAt (fun t => ampLp (weightAmp (labelWeight 1) (f t)))
      (ampLp (weightAmp (labelWeight 1) g)) s) :
    HasDerivAt (fun t => ampLp (toEnergy c (f t))) (ampLp (toEnergy c g)) s := by
  apply HasDerivAt.of_isLittleO
  refine (Asymptotics.isBigO_of_le' (c := Real.sqrt c.hbar) _ ?_).trans_isLittleO hd.isLittleO
  intro q
  let R := f q - f s - (q-s) • g
  have hR : Amplitude R := amplitude_sub (amplitude_sub (hf q) (hf s)) (line_valid hg _)
  have hRw : Amplitude (weightAmp (labelWeight 1) R) := by
    dsimp only [R]
    rw [weightAmp_sub, weightAmp_sub, weightAmp_real_smul]
    exact amplitude_sub (amplitude_sub (hw q) (hw s)) (line_valid hgw _)
  obtain ⟨he, hN⟩ := opening_energy_budget c hR hRw
  rw [← ampLp_norm he, ← ampLp_norm hRw, ← opening_energy_weight] at hN
  have heF (t : ℝ) : Amplitude (weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖)) (f t)) :=
    (opening_energy_budget c (hf t) (hw t)).1
  have heg : Amplitude (weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖)) g) :=
    (opening_energy_budget c hg hgw).1
  dsimp only [R] at hN
  rw [opening_weighted_remainder _ heF heg, opening_weighted_remainder _ hw hgw] at hN
  simpa only [opening_energy_weight] using hN

/-- The localized energy-coordinate norm grows by at most the forcing
allowance on either signed half of the interval. -/
theorem opening_energy_indicator (c : Constants) {S : Set Space3} (hS : MeasurableSet S)
    {L A : ℝ} (hL : 0 < L) {f g u : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hfW : ∀ s, Amplitude (weightAmp (labelWeight 1) (f s)))
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (g s))
    (hgW : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (weightAmp (labelWeight 1) (g s)))
    (hu : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (u s))
    (huW : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (weightAmp (labelWeight 1) (u s)))
    (hd : ∀ s ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun q => ampLp (weightAmp (labelWeight 1) (L • f q)))
      (ampLp (weightAmp (labelWeight 1) (g s))) s)
    (hDiag : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ r : Space3 → ℝ,
      ∀ᵐ k ∂volume, g s k = u s k + Complex.I • ((r k : ℂ) • f s k))
    (hSize : ∀ s ∈ Icc (-1 : ℝ) 1, normAmp (S.indicator (toEnergy c (u s))) ≤ L*A) :
    ∀ t ∈ Icc (-1 : ℝ) 1,
      normAmp (S.indicator (toEnergy c (f t))) ≤ normAmp (S.indicator (toEnergy c (f 0))) + A := by
  have hZero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  let F (s : ℝ) := toEnergy c (L • f s)
  have hFW (s : ℝ) : Amplitude (weightAmp (labelWeight 1) (L • f s)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hfW s) _
  have hF (s : ℝ) : Amplitude (F s) := (opening_energy_budget c (line_valid (hf s) L) (hFW s)).1
  have hA : 0 ≤ L*A := (Real.sqrt_nonneg _).trans (hSize 0 hZero)
  intro t ht
  have hMove := opening_interval_motion hS hF (abs_le.mpr ht) hA ?_
  · have hScale (s : ℝ) : normAmp (S.indicator (F s)) = L * normAmp (S.indicator (toEnergy c (f s))) := by
      dsimp only [F]
      rw [← opening_energy_weight c (L • f s), weightAmp_real_smul, opening_energy_weight]
      have hCut : S.indicator (L • toEnergy c (f s)) = L • S.indicator (toEnergy c (f s)) :=
        indicator_const_smul S L (toEnergy c (f s))
      rw [hCut, opening_normAmp_real_smul _ (annulus_indicator_valid hS
        (opening_energy_budget c (hf s) (hfW s)).1), abs_of_pos hL]
    rw [hScale t, hScale 0, ← mul_add] at hMove
    exact le_of_mul_le_mul_left hMove hL
  · intro s hs
    have hs' := uIcc_subset_Icc hZero ht hs
    obtain ⟨r, hr⟩ := hDiag s hs'
    refine ⟨toEnergy c (g s), toEnergy c (u s), (opening_energy_budget c (hg s hs') (hgW s hs')).1,
      (opening_energy_budget c (hu s hs') (huW s hs')).1,
      opening_energy_deriv c (fun a => line_valid (hf a) L) hFW (hg s hs') (hgW s hs') (hd s hs'),
      ⟨fun k => r k / L, ?_⟩, hSize s hs'⟩
    simpa only [F, opening_energy_weight] using
      opening_scaled_diagonal (fun k => Real.sqrt (c.hbar * ‖k‖)) hL hr

end QG.Scalar.Dynamics.Einstein
