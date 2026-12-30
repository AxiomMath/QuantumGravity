import QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate
import QG.Scalar.Fields.Probes.Moments.ResponseCoherentSquare
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Laboratory.Paths.PathLoads
import QG.Scalar.Dynamics.Einstein.Opening.OpeningGrowth

/-! Growth of the exact frequency-weighted norm along a signed opening path. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amp_density_integral from QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private norm_le_labelWeight sq_weightAmp from QG.Scalar.Laboratory.Paths.PathLoads
open private opening_normAmp_real_smul opening_scaled_diagonal opening_weighted_remainder from
  QG.Scalar.Dynamics.Einstein.Opening.OpeningGrowth

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The exact frequency weight is dominated by the first label weight. -/
theorem broad_frequency_valid {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp (labelWeight 1) f)) :
    Amplitude (weightAmp (fun k => ‖k‖) f) ∧
      normAmp (weightAmp (fun k => ‖k‖) f) ≤ normAmp (weightAmp (labelWeight 1) f) := by
  have hBudget := weightAmp_budget (w := fun k : Space3 => ‖k‖) hf
    continuous_norm.measurable hw zero_le_one fun k => by
      simpa only [one_mul, abs_of_nonneg (norm_nonneg k), abs_of_nonneg (labelWeight_nonneg 1 k)]
        using norm_le_labelWeight k
  simpa only [one_mul] using hBudget

private theorem broad_frequency_deriv {f : ℝ → Amp} {g : Amp} {s : ℝ}
    (hf : ∀ t, Amplitude (f t)) (hw : ∀ t, Amplitude (weightAmp (labelWeight 1) (f t)))
    (hg : Amplitude g) (hgw : Amplitude (weightAmp (labelWeight 1) g))
    (hd : HasDerivAt (fun t => ampLp (weightAmp (labelWeight 1) (f t)))
      (ampLp (weightAmp (labelWeight 1) g)) s) :
    HasDerivAt (fun t => ampLp (weightAmp (fun k => ‖k‖) (f t)))
      (ampLp (weightAmp (fun k => ‖k‖) g)) s := by
  apply HasDerivAt.of_isLittleO
  refine (Asymptotics.isBigO_of_le' (c := 1) _ ?_).trans_isLittleO hd.isLittleO
  intro q
  let R := f q - f s - (q-s) • g
  have hR : Amplitude R := amplitude_sub (amplitude_sub (hf q) (hf s)) (line_valid hg _)
  have hRw : Amplitude (weightAmp (labelWeight 1) R) := by
    dsimp only [R]
    rw [weightAmp_sub, weightAmp_sub, weightAmp_real_smul]
    exact amplitude_sub (amplitude_sub (hw q) (hw s)) (line_valid hgw _)
  obtain ⟨hFreq, hNorm⟩ := broad_frequency_valid hR hRw
  rw [← ampLp_norm hFreq, ← ampLp_norm hRw] at hNorm
  dsimp only [R] at hNorm
  rw [opening_weighted_remainder _ (fun t => (broad_frequency_valid (hf t) (hw t)).1)
    (broad_frequency_valid hg hgw).1, opening_weighted_remainder _ hw hgw] at hNorm
  simpa only [one_mul] using hNorm

/-- The frequency-weighted norm grows by at most a factor of two under
the half-norm forcing bound on either signed half of the interval. -/
theorem broad_frequency_growth {L : ℝ} (hL : 0 < L) {f g u : ℝ → Amp}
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
      L * (1 / 2) * normAmp (weightAmp (fun k => ‖k‖) (f s))) :
    ∀ t ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (fun k => ‖k‖) (f t)) ≤ 2 * normAmp (weightAmp (fun k => ‖k‖) (f 0)) := by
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
  have hCont : ContinuousOn P (Icc (-1 : ℝ) 1) := by
    have hLp : ContinuousOn (fun s => ampLp (F s)) (Icc (-1 : ℝ) 1) :=
      fun s hs => (hDiff s hs).continuousAt.continuousWithinAt
    refine (hLp.norm.const_mul L⁻¹).congr fun s _ => ?_
    change P s = L⁻¹ * ‖ampLp (F s)‖
    rw [ampLp_norm (hF s), hScale, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  have hZero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨p, hp, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hZero⟩ hCont
  let A := L * (1/2) * P p
  have hA : 0 ≤ A := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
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
    refine ⟨W (g s), W (u s), (broad_frequency_valid (hg s hs') (hgW s hs')).1,
      hu s hs', hDiff s hs', ⟨fun k => r k / L, opening_scaled_diagonal (fun k => ‖k‖) hL hr⟩, ?_⟩
    rw [indicator_univ]
    exact (hSize s hs').trans (mul_le_mul_of_nonneg_left (hMax hs') (by positivity))

/-- The physical coherent square centre is the squared frequency-weighted norm. -/
theorem broad_frequency_center {c : Constants} {f : Amp}
    (hw : Amplitude (weightAmp (fun k => ‖k‖) f)) :
    responseCoherentSquareCenter (toAmp c (toEnergy c f)) =
      normAmp (weightAmp (fun k => ‖k‖) f)^2 := by
  unfold responseCoherentSquareCenter
  rw [← amp_density_integral hw]
  apply integral_congr_ae
  filter_upwards [toAmp_toEnergy c f] with k hk
  rw [sq_weightAmp]
  simp only [ScalarModel.sq, hk]

end QG.Scalar.Dynamics.Radiation
