import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyGrowth

/-! A reverse lower bound for the frequency-weighted norm. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private opening_normAmp_real_smul opening_scaled_diagonal from QG.Scalar.Dynamics.Einstein.Opening.OpeningGrowth
open private broad_frequency_deriv from QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyGrowth

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The quarter-norm forcing bound keeps the frequency-weighted norm
above half of its initial value on either signed half of the interval. -/
theorem broad_frequency_reverse {L : ℝ} (hL : 0 < L) {f g u : ℝ → Amp}
    (hf : ∀ s, Amplitude (f s))
    (hfW : ∀ s, Amplitude (weightAmp (labelWeight 1) (f s)))
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (g s))
    (hgW : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (weightAmp (labelWeight 1) (g s)))
    (hu : ∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (weightAmp (fun k => ‖k‖) (u s)))
    (hd : ∀ s ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun q => ampLp (weightAmp (labelWeight 1) (L • f q)))
      (ampLp (weightAmp (labelWeight 1) (g s))) s)
    (hDiag : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ r : Space3 → ℝ,
      ∀ᵐ k ∂volume, g s k = u s k + Complex.I • ((r k : ℂ) • f s k))
    (hSize : ∀ s ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (fun k => ‖k‖) (u s)) ≤
      L * (1 / 4) * normAmp (weightAmp (fun k => ‖k‖) (f s))) :
    ∀ t ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (fun k => ‖k‖) (f 0)) ≤ 2 * normAmp (weightAmp (fun k => ‖k‖) (f t)) := by
  let W := weightAmp (fun k => ‖k‖)
  let F (s : ℝ) := W (L • f s)
  let P (s : ℝ) := normAmp (W (f s))
  have hFW (s : ℝ) : Amplitude (weightAmp (labelWeight 1) (L • f s)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hfW s) _
  have hF (s : ℝ) : Amplitude (F s) := (broad_frequency_valid (line_valid (hf s) _) (hFW s)).1
  have hDiff (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
      HasDerivAt (fun q => ampLp (F q)) (ampLp (W (g s))) s :=
    broad_frequency_deriv (fun q => line_valid (hf q) _) hFW (hg s hs) (hgW s hs) (hd s hs)
  have hScale (s : ℝ) : normAmp (F s) = L * P s := by
    dsimp only [F, P, W]
    rw [weightAmp_real_smul, opening_normAmp_real_smul _ (broad_frequency_valid (hf s) (hfW s)).1,
      abs_of_pos hL]
  have hGrowth : ∀ s ∈ Icc (-1 : ℝ) 1, P s ≤ 2 * P 0 :=
    broad_frequency_growth hL hf hfW hg hgW hu hd hDiag fun s hs =>
      (hSize s hs).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by norm_num) hL.le) (Real.sqrt_nonneg _))
  let A := L * (1 / 2) * P 0
  have hA : 0 ≤ A := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  intro t ht
  have hTime : |-t| ≤ (1 : ℝ) := by rw [abs_neg]; exact abs_le.mpr ht
  have hReverse := opening_interval_motion (S := univ) MeasurableSet.univ
    (fun s => hF (s+t)) hTime hA ?_
  · simp only [indicator_univ, neg_add_cancel, zero_add, hScale] at hReverse
    change P 0 ≤ 2 * P t
    apply le_of_mul_le_mul_left _ hL
    dsimp only [A] at hReverse
    linarith only [hReverse]
  · intro s hs
    have hs' : s+t ∈ Icc (-1 : ℝ) 1 := by
      rcases mem_uIcc.mp hs with h | h <;>
        exact ⟨by linarith only [h.1, h.2, ht.1], by linarith only [h.1, h.2, ht.2]⟩
    obtain ⟨r, hr⟩ := hDiag (s+t) hs'
    refine ⟨W (g (s+t)), W (u (s+t)), (broad_frequency_valid (hg (s+t) hs') (hgW (s+t) hs')).1,
      hu (s+t) hs', (hDiff (s+t) hs').comp_add_const s t,
      ⟨fun k => r k / L, opening_scaled_diagonal (fun k => ‖k‖) hL hr⟩, ?_⟩
    rw [indicator_univ]
    calc
      _ ≤ L * (1 / 4) * P (s+t) := hSize (s+t) hs'
      _ ≤ L * (1 / 4) * (2 * P 0) := mul_le_mul_of_nonneg_left (hGrowth (s+t) hs') (by positivity)
      _ = A := by dsimp only [A]; ring

end QG.Scalar.Dynamics.Radiation
