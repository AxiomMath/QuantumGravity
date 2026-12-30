import QG.Scalar.Dynamics.Einstein.Opening.OpeningGrowth

/-! Relative drift of the energy-coordinate norm on a signed opening path. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private opening_energy_weight opening_energy_budget opening_energy_deriv
  opening_normAmp_real_smul opening_scaled_diagonal from QG.Scalar.Dynamics.Einstein.Opening.OpeningGrowth

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Relative forcing in the energy coordinate bounds the absolute norm drift
by twice the forcing coefficient times the incident norm. -/
theorem broad_energy_drift (c : Constants) {L ε : ℝ} (hL : 0 < L) (he : 0 < ε) (he' : ε ≤ 1/2)
    {f g u : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hfW : ∀ s, Amplitude (weightAmp (labelWeight 1) (f s)))
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (g s))
    (hgW : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (weightAmp (labelWeight 1) (g s)))
    (hu : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (u s))
    (huW : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (weightAmp (labelWeight 1) (u s)))
    (hd : ∀ s ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun q => ampLp (weightAmp (labelWeight 1) (L • f q)))
      (ampLp (weightAmp (labelWeight 1) (g s))) s)
    (hDiag : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ r : Space3 → ℝ,
      ∀ᵐ k ∂volume, g s k = u s k + Complex.I • ((r k : ℂ) • f s k))
    (hSize : ∀ s ∈ Icc (-1 : ℝ) 1, normAmp (toEnergy c (u s)) ≤
      L * ε * normAmp (toEnergy c (f s))) :
    ∀ t ∈ Icc (-1 : ℝ) 1,
      |normAmp (toEnergy c (f t)) - normAmp (toEnergy c (f 0))| ≤
        2 * ε * normAmp (toEnergy c (f 0)) := by
  let F (s : ℝ) := toEnergy c (L • f s)
  let P (s : ℝ) := normAmp (toEnergy c (f s))
  have hFW (s : ℝ) : Amplitude (weightAmp (labelWeight 1) (L • f s)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hfW s) _
  have hF (s : ℝ) : Amplitude (F s) := (opening_energy_budget c (line_valid (hf s) _) (hFW s)).1
  have hDiff (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
      HasDerivAt (fun q => ampLp (F q)) (ampLp (toEnergy c (g s))) s :=
    opening_energy_deriv c (fun q => line_valid (hf q) _) hFW (hg s hs) (hgW s hs) (hd s hs)
  have hScale (s : ℝ) : normAmp (F s) = L * P s := by
    dsimp only [F, P]
    rw [← opening_energy_weight c (L • f s), weightAmp_real_smul, opening_energy_weight,
      opening_normAmp_real_smul _ (opening_energy_budget c (hf s) (hfW s)).1, abs_of_pos hL]
  have hCont : ContinuousOn P (Icc (-1 : ℝ) 1) := by
    have hLp : ContinuousOn (fun s => ampLp (F s)) (Icc (-1 : ℝ) 1) :=
      fun s hs => (hDiff s hs).continuousAt.continuousWithinAt
    refine (hLp.norm.const_mul L⁻¹).congr fun s _ => ?_
    change P s = L⁻¹ * ‖ampLp (F s)‖
    rw [ampLp_norm (hF s), hScale, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  have hZero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨p, hp, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hZero⟩ hCont
  have hUpper : ∀ t ∈ Icc (-1 : ℝ) 1, P t ≤ P 0 + ε * P p := by
    have hAllowance (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
        normAmp (toEnergy c (u s)) ≤ L * (ε * P p) := by
      rw [← mul_assoc]
      exact (hSize s hs).trans (mul_le_mul_of_nonneg_left (hMax hs) (mul_nonneg hL.le he.le))
    simpa only [indicator_univ] using opening_energy_indicator c MeasurableSet.univ hL hf hfW
      hg hgW hu huW hd hDiag (fun s hs => by simpa only [indicator_univ] using hAllowance s hs)
  have hMaxBound : P p ≤ 2 * P 0 := by
    have hHalf := mul_le_mul_of_nonneg_right he' (show 0 ≤ P p from Real.sqrt_nonneg _)
    linarith only [hUpper p hp, hHalf]
  have hBudget : ε * P p ≤ 2 * ε * P 0 :=
    (mul_le_mul_of_nonneg_left hMaxBound he.le).trans_eq (by ring)
  intro t ht
  change |P t - P 0| ≤ 2 * ε * P 0
  have hReverse : P 0 ≤ P t + 2 * ε * P 0 := by
    have hTime : |-t| ≤ (1 : ℝ) := by rw [abs_neg]; exact abs_le.mpr ht
    have hAllowance := mul_nonneg hL.le
      (mul_nonneg (mul_nonneg zero_le_two he.le) (show 0 ≤ P 0 from Real.sqrt_nonneg _))
    have hMove := opening_interval_motion (S := univ) MeasurableSet.univ
      (fun s => hF (s+t)) hTime hAllowance ?_
    · simp only [indicator_univ, neg_add_cancel, zero_add, hScale] at hMove
      apply le_of_mul_le_mul_left _ hL
      linarith only [hMove]
    · intro s hs
      have hs' : s+t ∈ Icc (-1 : ℝ) 1 := by
        rcases mem_uIcc.mp hs with h | h <;>
          exact ⟨by linarith only [h.1, h.2, ht.1], by linarith only [h.1, h.2, ht.2]⟩
      obtain ⟨r, hr⟩ := hDiag (s+t) hs'
      refine ⟨toEnergy c (g (s+t)), toEnergy c (u (s+t)),
        (opening_energy_budget c (hg (s+t) hs') (hgW (s+t) hs')).1,
        (opening_energy_budget c (hu (s+t) hs') (huW (s+t) hs')).1,
        (hDiff (s+t) hs').comp_add_const s t, ⟨fun k => r k / L, ?_⟩, ?_⟩
      · simpa only [F, opening_energy_weight] using
          opening_scaled_diagonal (fun k => Real.sqrt (c.hbar * ‖k‖)) hL hr
      · rw [indicator_univ]
        calc
          _ ≤ L * ε * P (s+t) := hSize (s+t) hs'
          _ ≤ L * (ε * P p) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left (hMax hs') (mul_nonneg hL.le he.le)
          _ ≤ _ := mul_le_mul_of_nonneg_left hBudget hL.le
  exact abs_le.mpr ⟨by linarith only [hReverse], by linarith only [hUpper t ht, hBudget]⟩

end QG.Scalar.Dynamics.Radiation
