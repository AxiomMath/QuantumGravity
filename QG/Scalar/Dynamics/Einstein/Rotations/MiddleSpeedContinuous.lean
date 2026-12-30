import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Operators.ShiftPlane

/-! The finite middle velocity is continuous in the unweighted label norm. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Fields Radiation
open private middle_speed_polar_sub from QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_ae_eq normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private ampLp_finite_sum from QG.Scalar.Fields.Operators.ShiftPlane
open private idealColourAmp_ae_zero from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : Finset ℕ) {l : ℝ} (hl : 1 ≤ l)

private theorem middle_speed_unweighted_sub :
    ∃ K : ℝ, ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      normAmp (middleSpeed C w I hl hf - middleSpeed C w I hl hg) ≤
        K * (normAmp f + normAmp g) * normAmp (f - g) := by
  let coeff (i : ℕ) := (3 / c.hbar) * ‖newtonCubicBlock C w i‖ * l^2
  refine ⟨∑ i ∈ I, coeff i, ?_⟩
  intro f g hf hg
  have hl₀ := zero_lt_one.trans_le hl
  let hp := amplitude_add hf hg
  let hq := amplitude_sub hf hg
  let V (i : ℕ) := middlePolar C w i hl hp hq
  have hV (i : ℕ) : Amplitude (V i) :=
    dilate_valid (inv_pos.mpr hl₀) (idealColourVelocityPolar_amplitude completedSectors c
      (newtonCubicBlock C w i) (dilate_valid hl₀ (line_valid hp l)) (dilate_valid hl₀ (line_valid hq l)))
  have hShell (i : ℕ) :
      normAmp (V i) ≤ coeff i * (normAmp f + normAmp g) * normAmp (f - g) := by
    change normAmp (middlePolar C w i hl hp hq) ≤ _
    unfold middlePolar
    rw [normAmp_dilate (inv_pos.mpr hl₀)]
    have hBound := idealColourVelocityPolar_norm completedSectors c (newtonCubicBlock C w i)
      (dilate_valid hl₀ (line_valid hp l)) (dilate_valid hl₀ (line_valid hq l))
    simp only [normAmp_dilate hl₀, normAmp_real_smul l hp, normAmp_real_smul l hq,
      abs_of_pos hl₀] at hBound
    refine hBound.trans ?_
    calc
      _ = coeff i * normAmp (f + g) * normAmp (f - g) := by dsimp only [coeff]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (normAmp_add_bound hf hg) (by dsimp only [coeff]; positivity [c.quantum]))
        (Real.sqrt_nonneg _)
  rw [← normAmp_ae_eq (middle_speed_polar_sub C w I hl hf hg hp hq rfl rfl)]
  change normAmp (∑ i ∈ I, V i) ≤ _
  obtain ⟨hSum, hLp⟩ := ampLp_finite_sum I V hV
  rw [← ampLp_norm hSum, hLp]
  calc
    _ ≤ ∑ i ∈ I, ‖ampLp (V i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, coeff i * (normAmp f + normAmp g) * normAmp (f - g) :=
      Finset.sum_le_sum fun i _ => (ampLp_norm (hV i)).le.trans (hShell i)
    _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]

/-- At fixed dilation and shell set, the middle velocity is continuous
along every unweighted continuous amplitude curve. -/
theorem middle_speed_continuous {f : ℝ → Amp} {T : Set ℝ}
    (hf : ∀ s, Amplitude (f s)) (hc : ContinuousOn (fun s => ampLp (f s)) T) :
    ContinuousOn (fun s => ampLp (middleSpeed C w I hl (hf s))) T := by
  obtain ⟨K, hBound⟩ := middle_speed_unweighted_sub C w I hl
  let F (s : ℝ) := ampLp (f s)
  let U (s : ℝ) := ampLp (middleSpeed C w I hl (hf s))
  have hU (s : ℝ) : Amplitude (middleSpeed C w I hl (hf s)) :=
    (middle_support C w I hl (hf s)).1
  intro s hs
  change Tendsto U (nhdsWithin s T) (nhds (U s))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hDist (q : ℝ) : dist (U q) (U s) ≤ K * (‖F q‖ + ‖F s‖) * dist (F q) (F s) := by
    simpa only [U, F, dist_eq_norm, ← ampLp_sub (hU q) (hU s), ← ampLp_sub (hf q) (hf s),
      ampLp_norm (amplitude_sub (hU q) (hU s)), ampLp_norm (amplitude_sub (hf q) (hf s)),
      ampLp_norm (hf q), ampLp_norm (hf s)] using hBound (hf q) (hf s)
  have hF : Tendsto F (nhdsWithin s T) (nhds (F s)) := hc s hs
  have hLimit := ((tendsto_const_nhds (x := K)).mul (hF.norm.add_const ‖F s‖)).mul
    (tendsto_iff_dist_tendsto_zero.mp hF)
  refine squeeze_zero (fun _ => dist_nonneg) hDist ?_
  simpa only [mul_zero] using hLimit

/-- Changing the input representative almost everywhere preserves the
middle velocity almost everywhere. -/
theorem middle_speed_ae {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : f =ᵐ[volume] g) :
    middleSpeed C w I hl hf =ᵐ[volume] middleSpeed C w I hl hg := by
  obtain ⟨K, hBound⟩ := middle_speed_unweighted_sub C w I hl
  have hZero : normAmp (f - g) = 0 := by
    rw [← normAmp_zero]
    apply normAmp_ae_eq
    filter_upwards [he] with k hk
    exact sub_eq_zero.mpr hk
  have hDiff := hBound hf hg
  rw [hZero, mul_zero] at hDiff
  have hVel := idealColourAmp_ae_zero
    (amplitude_sub (middle_support C w I hl hf).1 (middle_support C w I hl hg).1)
    (le_antisymm hDiff (Real.sqrt_nonneg _))
  filter_upwards [hVel] with k hk
  exact sub_eq_zero.mp hk

end QG.Scalar.Dynamics.Einstein
