import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveJet
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseWeightedTaylor
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingBand
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

/-! The weighted strength jet on increments of size at most the inverse scale. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private ampLp_real_smul weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Eventually, an inverse-scale increment from any point in the half-width
interval stays strictly inside the full response interval. -/
theorem response_increment_inside {G L : ℕ → ℝ} (hG : ∀ n, 1 ≤ G n)
    (hL : Tendsto L atTop atTop) (hSlow : subpower atTop L G 0) :
    ∀ᶠ n in atTop, ∀ b t : ℝ, |b| ≤ responseWidth (G n) / 2 → |t| ≤ (L n)⁻¹ →
      |b| + |t| < responseWidth (G n) := by
  have hCube := closing_pair_subpower_mul hL hSlow (closing_pair_subpower_mul hL hSlow hSlow)
  have hPrice := closing_pair_subpower_mul hL (response_constant_cost hL 4) hCube
  filter_upwards [hPrice 1 zero_lt_one, hL.eventually_gt_atTop (0 : ℝ)] with n hPrice hLn b t hb ht
  have hGn : 0 < G n := zero_lt_one.trans_le (hG n)
  have hCube₀ := pow_pos hGn 3
  have hLarge : 4 * (G n)^3 ≤ L n := by
    simpa only [abs_mul, abs_of_nonneg hGn.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      zero_add, Real.rpow_one, pow_succ, pow_zero, one_mul, mul_assoc] using hPrice
  have hStrict : 2 * (G n)^3 < L n := (show 2 * (G n)^3 < 4 * (G n)^3 by linarith).trans_le hLarge
  have hInv : (L n)⁻¹ < responseWidth (G n) / 2 := by
    calc
      _ < (2 * (G n)^3)⁻¹ := (inv_lt_inv₀ hLn (by positivity)).mpr hStrict
      _ = _ := by unfold responseWidth; field_simp [hGn.ne']
  linarith [ht.trans_lt hInv]

/-- The common weighted Taylor coefficients have subpower size. For all
inverse-scale increments the normalized remainder has order-one cost at most `L`. -/
theorem ResponseCurve.increment {G L b : ℕ → ℝ} {x : ℕ → ℝ → Amp} (h : ResponseCurve G x)
    (hG : ∀ n, 1 ≤ G n) (hL : Tendsto L atTop atTop) (hSlow : subpower atTop L G 0)
    (hb : ∀ᶠ n in atTop, |b n| ≤ responseWidth (G n) / 2) :
    ∃ (d e : ℕ → Amp) (r : ℕ → ℝ → Amp), ScaleLabel L d ∧ ScaleLabel L e ∧
      ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ (L n)⁻¹ →
        Amplitude (x n (b n + t)) ∧ Amplitude (r n t) ∧
        Amplitude (weightAmp (labelWeight 1) (r n t)) ∧
        normAmp (weightAmp (labelWeight 1) (r n t)) ≤ L n ∧
        x n (b n + t) =ᵐ[volume] x n (b n) + t • d n + t^2 • e n + t^3 • r n t := by
  have hb' : ∀ᶠ n in atTop, |b n| < responseWidth (G n) :=
    hb.mono fun n hn => hn.trans_lt (half_lt_self (response_width_pos (hG n)))
  have hLocal := (h.regular.and hb').mono fun n hn =>
    response_label_taylor (x := x n) (u := b n)
      ((response_near hn.2).mono fun t ht => ⟨(hn.1 t ht).1, fun m => ((hn.1 t ht).2 m).1⟩)
      (fun m => ((hn.1 (b n) hn.2).2 m).2)
  obtain ⟨d, hd⟩ := hLocal.choice
  obtain ⟨e, he⟩ := hd.choice
  have hData := he.mono fun _ ⟨_, hn⟩ => And.intro hn.1 hn.2.1
  have hFirst : ScaleLabel L d := by
    refine ⟨hData.mono fun _ hn => ⟨hn.1.1, fun m => (hn.1.2 m).1⟩, ?_⟩
    intro m ε hε
    obtain ⟨D, _, hPrice⟩ := h.price m
    filter_upwards [hb', hPrice, hData, ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop D]
      with n hn hPrice hJet hLarge
    rw [← ampLp_norm (hJet.1.2 m).1]
    change ‖responseLabel m (d n)‖ ≤ _
    rw [(hJet.1.2 m).2]
    exact (hPrice (b n) hn).first.trans hLarge
  have hSecond : ScaleLabel L e := by
    refine ⟨hData.mono fun _ hn => ⟨hn.2.1, fun m => (hn.2.2 m).1⟩, ?_⟩
    intro m ε hε
    obtain ⟨D, hD, hPrice⟩ := h.price m
    have hCost := closing_pair_subpower_mul hL (response_constant_cost hL D) hSlow
    filter_upwards [hb', hPrice, hData, hCost ε hε] with n hn hPrice hJet hLarge
    have hNonneg := mul_nonneg hD (zero_le_one.trans (hG n))
    rw [← ampLp_norm (hJet.2.2 m).1]
    change ‖responseLabel m (e n)‖ ≤ _
    rw [(hJet.2.2 m).2, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    calc
      _ ≤ D * G n := (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hPrice (b n) hn).second
      _ ≤ _ := by simpa only [zero_add, abs_of_nonneg hNonneg] using hLarge
  let p (n : ℕ) (t : ℝ) := x n (b n) + t • d n + t^2 • e n
  let r (n : ℕ) (t : ℝ) := (t^3)⁻¹ • (x n (b n + t) - p n t)
  refine ⟨d, e, r, hFirst, hSecond, ?_⟩
  obtain ⟨D, hD, hPrice⟩ := h.price 1
  have hCost := closing_pair_subpower_mul hL (response_constant_cost hL D)
    (closing_pair_subpower_mul hL hSlow hSlow)
  filter_upwards [hb, hb', h.regular, hData, hPrice, hCost 1 zero_lt_one,
    response_increment_inside hG hL hSlow] with n hb hb' hReg hJet hPrice hCost hInside t ht
  have ht' := (abs_add_le (b n) t).trans_lt (hInside (b n) t hb ht)
  have hSegment := ordConnected_Ioo.uIcc_subset (abs_lt.mp hb') (abs_lt.mp ht')
  have hTaylor := response_weighted_taylor (b := b n) (t := t)
    (fun s hs => hPrice s (abs_lt.mpr (hSegment hs)))
  have hBase := hReg (b n) hb'
  have hValue := hReg (b n + t) ht'
  have hp : Amplitude (p n t) :=
    amplitude_add (amplitude_add hBase.1 (line_valid hJet.1.1 _)) (line_valid hJet.2.1 _)
  have hp1 : Amplitude (weightAmp (labelWeight 1) (p n t)) := by
    simp only [p, weighted_amp_add, weightAmp_real_smul]
    exact amplitude_add (amplitude_add (hBase.2 1).1 (line_valid (hJet.1.2 1).1 _))
      (line_valid (hJet.2.2 1).1 _)
  have hDiff : Amplitude (weightAmp (labelWeight 1) (x n (b n + t) - p n t)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hValue.2 1).1 hp1
  have hRead : responseLabel 1 (p n t) = responseLabel 1 (x n (b n)) +
      t • iteratedDeriv 1 (fun s => responseLabel 1 (x n s)) (b n) +
      t^2 • ((1/2 : ℝ) • iteratedDeriv 2 (fun s => responseLabel 1 (x n s)) (b n)) := by
    simp only [responseLabel, p, weighted_amp_add, weightAmp_real_smul]
    have hLinear := (hJet.1.2 1).2
    have hQuadratic := (hJet.2.2 1).2
    unfold responseLabel at hLinear hQuadratic
    rw [ampLp_add (amplitude_add (hBase.2 1).1 (line_valid (hJet.1.2 1).1 _))
        (line_valid (hJet.2.2 1).1 _), ampLp_add (hBase.2 1).1 (line_valid (hJet.1.2 1).1 _),
      ampLp_real_smul (hJet.1.2 1).1, ampLp_real_smul (hJet.2.2 1).1, hLinear, hQuadratic]
  have hBound : normAmp (weightAmp (labelWeight 1) (x n (b n + t) - p n t)) ≤
      D * (G n)^2 / 2 * |t|^3 := by
    rw [← ampLp_norm hDiff, weightAmp_sub, ampLp_sub (hValue.2 1).1 hp1]
    change ‖responseLabel 1 (x n (b n + t)) - responseLabel 1 (p n t)‖ ≤ _
    rw [hRead]
    exact hTaylor
  have hPrice₀ : 0 ≤ D * (G n)^2 := mul_nonneg hD (sq_nonneg _)
  have hLarge : D * (G n)^2 ≤ L n := by
    simpa only [zero_add, Real.rpow_one, ← pow_two, abs_of_nonneg hPrice₀] using hCost
  have hLarge' : D * (G n)^2 / 2 ≤ L n :=
    (half_le_self hPrice₀).trans hLarge
  refine ⟨hValue.1, line_valid (amplitude_sub hValue.1 hp) _, ?_, ?_, EventuallyEq.of_eq ?_⟩
  · dsimp only [r]
    rw [weightAmp_real_smul]
    exact line_valid hDiff _
  · dsimp only [r]
    rw [weightAmp_real_smul, normAmp_real_smul _ hDiff, abs_inv, abs_pow]
    rcases eq_or_ne t 0 with rfl | ht₀
    · simpa using hPrice₀.trans hLarge
    · calc
        _ ≤ (|t|^3)⁻¹ * (D * (G n)^2 / 2 * |t|^3) :=
          mul_le_mul_of_nonneg_left hBound (by positivity)
        _ = D * (G n)^2 / 2 := by
          rw [mul_comm (D * (G n)^2 / 2), ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 3 (abs_ne_zero.mpr ht₀)), one_mul]
        _ ≤ L n := hLarge'
  · change x n (b n + t) = p n t + t^3 • ((t^3)⁻¹ • (x n (b n + t) - p n t))
    rcases eq_or_ne t 0 with rfl | ht₀
    · simp [p]
    · rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 ht₀), one_smul]
      abel

end QG.Scalar.Dynamics.Einstein
