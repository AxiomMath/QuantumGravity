import QG.ScalarModel.Amplitudes
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
import QG.Boson.WeightedPair.Radial

/-! An incoming infrared gain for the literal scalar interval Wick comparison. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open private cutoff_scale from QG.Boson.DyadicBound
open private wick_moment_bound frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

/-- Transfer the literal dyadic aperture at an incoming momentum to an
output radius. This bound holds on each contributing shell. -/
private theorem areaWick_radius_le (cut : ShearCut) (k : Shell 3)
    (hc : cut.weight k ≠ 0) (i j : Fin 3) : ‖k j‖ ^ 2 ≤ 8 * ‖k i‖ := by
  obtain ⟨r, hr, hu, hl⟩ := cutoff_scale cut k hc
  have hr₁ : 1 ≤ r := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hlog : Real.log (2 + r) ≤ 2 + r - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hs : Real.sqrt (Real.log (2 + r)) ≤ 2 * r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hlog.trans ?_⟩
    nlinarith [mul_nonneg hr₀.le (sub_nonneg.mpr hr₁)]
  have hi := (hl i).le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs hr₀.le) (norm_nonneg _))
  have hj := pow_le_pow_left₀ (mul_nonneg hr₀.le (norm_nonneg _)) (hu j) 2
  apply le_of_mul_le_mul_left _ (show 0 < r ^ 2 by positivity)
  calc
    r ^ 2 * ‖k j‖ ^ 2 = (r * ‖k j‖)^2 := by ring
    _ ≤ 2^2 := hj
    _ ≤ 4 * (r * (2 * r) * ‖k i‖) := by linarith only [hi]
    _ = r ^ 2 * (8 * ‖k i‖) := by ring

/-- A single incoming fractional momentum weight can be removed from
the literal cut symbol with a square-integrable bound on an output. -/
private theorem areaWick_symbol_div_le (cut : ShearCut) {C : ℝ} (hC : 0 ≤ C)
    {K : Shell 3 → Spins 3 → ℂ}
    (hK : ∀ k a j, ‖K k a‖ ≤ C * shellMajorant cut.first (k j))
    (hZero : ∀ k a, cut.weight k = 0 → K k a = 0)
    (k : Shell 3) (a : Spins 3) :
    ‖K k a / (↑(‖k 0‖ ^ (1/8 : ℝ)) : ℂ)‖ ≤ 2 * C * WeightedPair.radialPair (k 1) := by
  by_cases hk : K k a = 0
  · simp only [hk, zero_div, norm_zero]
    exact mul_nonneg (by positivity) (WeightedPair.radialPair_nonneg _)
  have hcut : cut.weight k ≠ 0 := fun h => hk (hZero k a h)
  obtain ⟨hp, _, _⟩ := WeightedPair.shellMajorant_support hk (hK k a 0)
  obtain ⟨hq, hq₂, hb⟩ := WeightedPair.shellMajorant_support hk (hK k a 1)
  have hpw : 0 < ‖k 0‖ ^ (1/8 : ℝ) := Real.rpow_pos_of_pos hp _
  have hquarter : ‖k 1‖ ^ (1/4 : ℝ) ≤ 2 * ‖k 0‖ ^ (1/8 : ℝ) := by
    have h := Real.rpow_le_rpow (sq_nonneg _) (areaWick_radius_le cut k hcut 0 1)
      (by norm_num : (0 : ℝ) ≤ 1/8)
    rw [← Real.rpow_natCast_mul (norm_nonneg (k 1)), Real.mul_rpow (by norm_num) hp.le] at h
    norm_num at h
    apply h.trans
    gcongr
    calc
      (8 : ℝ) ^ (1/8 : ℝ) ≤ 16 ^ (1/8 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ ≤ 16 ^ (1/4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpw.le, WeightedPair.radialPair, ite_eq_left hq₂]
  apply (div_le_iff₀ hpw).2
  calc
    ‖K k a‖ ≤ C / ‖k 1‖ := hb
    _ = (C * ‖k 1‖ ^ (-5/4 : ℝ)) * ‖k 1‖ ^ (1/4 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hq]
      norm_num [Real.rpow_neg_one, div_eq_mul_inv]
    _ ≤ (C * ‖k 1‖ ^ (-5/4 : ℝ)) * (2 * ‖k 0‖ ^ (1/8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hquarter (by positivity)
    _ = _ := by ring

def areaWickIncoming (k : Space3) : ℝ := ‖k‖ ^ (1/8 : ℝ)

set_option maxHeartbeats 750000 in
/-- The actual unshifted Wick polynomial has a vacuum moment controlled by
one fractional spatial momentum on the real input leg. The output uses
the same white frame for every shift. -/
theorem areaWick_moment_incoming {c : Constants} (A : Shear c) :
    ∃ D > 0, ∀ (b : WhiteBasis) (d : realFrameSpace)
      (_hd : Amplitude (weightedAmp (frameRep d) areaWickIncoming)),
      Real.sqrt ((A.form d).moment b) ≤ D *
        normAmp (weightedAmp (frameRep d) areaWickIncoming) * (5 + 3 * ‖d‖ + ‖d‖^2) := by
  obtain ⟨C, K, hC, hK, _, _, hB, hZero, hEval⟩ := QG.Scalar.Fields.rareReturn_supported_shear A
  let M (k : Space3) := 2 * C * WeightedPair.radialPair k
  let N : ℝ := Fintype.card (Spins 3)
  let S := ∫ k, M k ^ 2
  let D := N * Real.sqrt S
  have hM : MemLp M 2 volume := WeightedPair.radialPair_mem.const_mul _
  have hS : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hD : 0 ≤ D := mul_nonneg hN (Real.sqrt_nonneg _)
  refine ⟨D+1, by positivity, fun b d hd => ?_⟩
  let f := weightedAmp (frameRep d) areaWickIncoming
  let J (k : Shell 3) (a : Spins 3) := K k a / (↑(areaWickIncoming (k 0)) : ℂ)
  have hJ (a : Spins 3) : Measurable (fun k => J k a) := by
    have hw : Measurable (fun k : Shell 3 => areaWickIncoming (k 0)) :=
      (measurable_norm.comp (measurable_pi_apply 0)).pow_const _
    exact (hK a).div (Complex.continuous_ofReal.measurable.comp hw)
  have hBound (k : Shell 3) (a : Spins 3) : ‖J k a‖ ≤ M (k 1) :=
    areaWick_symbol_div_le A.cut hC.le hB hZero k a
  let T (a : Spins 3) (v w : realFrameSpace) :=
    ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => J k a) f (frameRep v) (frameRep w) p
  have hEq (v w : realFrameSpace) : A.A d v w = (∑ a, T a v w).re := by
    rw [hEval]
    congr 1
    refine Finset.sum_congr rfl fun a _ => integral_congr_ae (.of_forall fun p => ?_)
    let k := planeTriple p
    change K k a * frameRep d (k 0) (a 0) * frameRep v (k 1) (a 1) * frameRep w (k 2) (a 2) =
      J k a * f (k 0) (a 0) * frameRep v (k 1) (a 1) * frameRep w (k 2) (a 2)
    by_cases hz : K k a = 0
    · simp [J, hz]
    have hp := (WeightedPair.shellMajorant_support hz (hB k a 0)).1
    have hn : (↑(areaWickIncoming (k 0)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp _).ne'
    have hf : f (k 0) (a 0) = (↑(areaWickIncoming (k 0)) : ℂ) * frameRep d (k 0) (a 0) := rfl
    rw [hf]
    dsimp only [J]
    field_simp
  have hOp (v w : realFrameSpace) : ‖A.A d v w‖ ≤ D * normAmp f * ‖v‖ * ‖w‖ := by
    have h (a : Spins 3) : ‖T a v w‖ ≤ Real.sqrt S * normAmp f * ‖v‖ * ‖w‖ := by
      dsimp only [T, S]
      rw [← frame_normAmp v, ← frame_normAmp w]
      exact spinTriple_bound (a 0) (a 1) (a 2) (hJ a) hM (fun k => hBound k a)
        hd (frameRep_real v).1 (frameRep_real w).1
    rw [hEq]
    calc
      _ ≤ ∑ a, ‖T a v w‖ := (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
      _ ≤ ∑ _ : Spins 3, Real.sqrt S * normAmp f * ‖v‖ * ‖w‖ :=
        Finset.sum_le_sum fun a _ => h a
      _ = _ := by simp only [D, N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hSpin (a : Spins 3) :
      Summable (fun ij : ℕ × ℕ => ‖T a (b ij.1) (b ij.2)‖ ^ 2) ∧
      (∑' ij : ℕ × ℕ, ‖T a (b ij.1) (b ij.2)‖ ^ 2) ≤ S * normAmp f ^ 2 := by
    obtain ⟨hs, ht⟩ := spinTriple_hs (a 0) (a 1) (a 2) (hJ a) hM
      (fun k => hBound k a) hd (frame_real b)
    exact ⟨hs, ht.trans (mul_le_mul_of_nonneg_left (component_sq_le (a 0) hd) hS)⟩
  have hHS : (∑' ij : ℕ × ℕ, A.A d (b ij.1) (b ij.2)^2) ≤ (D * normAmp f)^2 := by
    have hle (ij : ℕ × ℕ) : A.A d (b ij.1) (b ij.2)^2 ≤
        N * ∑ a, ‖T a (b ij.1) (b ij.2)‖ ^ 2 := by
      have hn : |A.A d (b ij.1) (b ij.2)| ≤ ∑ a, ‖T a (b ij.1) (b ij.2)‖ := by
        rw [hEq]
        exact (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
      calc
        _ ≤ (∑ a, ‖T a (b ij.1) (b ij.2)‖)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hn 2
        _ ≤ _ := by
          simpa [N] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun _ : Spins 3 => (1 : ℝ)) (fun a => ‖T a (b ij.1) (b ij.2)‖)
    have hs : Summable (fun ij : ℕ × ℕ => N * ∑ a, ‖T a (b ij.1) (b ij.2)‖ ^ 2) :=
      (summable_sum fun a _ => (hSpin a).1).mul_left N
    refine ((A.hs b d).1.tsum_le_tsum hle hs).trans ?_
    rw [tsum_mul_left, Summable.tsum_finsetSum]
    · calc
        _ ≤ N * ∑ _ : Spins 3, S * normAmp f ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (hSpin a).2) hN
        _ = _ := by
          simp only [D, N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
            Real.sq_sqrt hS]
          ring
    · exact fun a _ => (hSpin a).1
  have hF : 0 ≤ normAmp f := Real.sqrt_nonneg _
  have hFactor : 0 ≤ 5 + 3 * ‖d‖ + ‖d‖^2 := by positivity
  suffices h : Real.sqrt ((A.form d).moment b) ≤ D * normAmp f * (5 + 3 * ‖d‖ + ‖d‖^2) by
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hF) hFactor)
  by_cases hz : d = 0
  · subst d
    have h0 : (A.form 0).moment b = 0 := by
      have h := A.moment_small b (t := 0) (by norm_num) (0 : realFrameSpace)
      exact le_antisymm (by simpa using h) (WickForm.moment_nonneg _ _)
    rw [h0, Real.sqrt_zero]
    exact mul_nonneg (mul_nonneg hD hF) hFactor
  let V := D * normAmp f / ‖d‖
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have he : V * ‖d‖ = D * normAmp f := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)
  have hs : (∑' ij : ℕ × ℕ, A.A d (b ij.1) (b ij.2)^2) ≤ V^2 * ‖d‖^2 := by
    rwa [← mul_pow, he]
  have ho (v w : realFrameSpace) : ‖A.A d v w‖ ≤ V * ‖d‖ * ‖v‖ * ‖w‖ := by
    rw [he]
    exact hOp v w
  refine (wick_moment_bound A d b hV hs ho).trans_eq ?_
  rw [show V * (5 * ‖d‖ + 3 * ‖d‖^2 + ‖d‖^3) =
    (V * ‖d‖) * (5 + 3 * ‖d‖ + ‖d‖^2) by ring, he]

end QG.Scalar.Laboratory
