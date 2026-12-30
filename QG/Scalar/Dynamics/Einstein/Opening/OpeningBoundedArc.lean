import QG.Scalar.Fields.Newton.Cubic.NewtonArcFlow
import QG.Scalar.Fields.Newton.Cubic.NewtonArcDriftSub
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion

/-! Signed arcs with a bounded forcing and an imaginary diagonal. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private arc_weighted_smul_sub from QG.Scalar.Fields.Newton.Cubic.NewtonArcDriftSub
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem boundedArc_weight_zero (w : Space3 → ℝ) : weightAmp w (0 : Amp) = 0 := by
  funext p
  simp [weightAmp]

/-- The forcing controls the order-two norm on the signed unit interval.
The full original field gives the derivative at every label order. -/
theorem opening_bounded_arc {B L : ℝ} (hB : 0 < B) (hL : 1 ≤ L)
    (F : ∀ {f : Amp}, Amplitude f → Amp)
    (hF : ∀ {f : Amp} (hf : Amplitude f),
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      Amplitude (F hf) ∧ (∀ m, Amplitude (weightAmp (labelWeight m) (F hf))) ∧
      (∀ᵐ p ∂volume, B < ‖p‖ → F hf p = 0))
    (hSize : ∀ {f : Amp} (hf : Amplitude f),
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight 2) f) ≤ 1 →
      ∃ u : Amp, Amplitude (weightAmp (labelWeight 2) u) ∧
        (∃ m : Space3 → ℝ, ∀ᵐ k ∂volume, F hf k = u k + Complex.I • ((m k : ℂ) • f k)) ∧
        normAmp (weightAmp (labelWeight 2) u) ≤ L / 4)
    (hLip : ∀ D > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        (∀ m, Amplitude (weightAmp (labelWeight m) g)) →
        normAmp (weightAmp (labelWeight 2) f) ≤ D →
        normAmp (weightAmp (labelWeight 2) g) ≤ D →
        normAmp (weightAmp (labelWeight 2) (F hf - F hg)) ≤
          K * normAmp (weightAmp (labelWeight 2) (f - g)))
    {x : Amp} (hx : Amplitude x) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) x))
    (hX : normAmp (weightAmp (labelWeight 2) x) ≤ 1 / 4) :
    ∃ (f : ℝ → Amp) (hf : ∀ t, Amplitude (f t)), f 0 = x ∧
      (∀ t m, Amplitude (weightAmp (labelWeight m) (f t))) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight 2) (f t)) ≤ 1 / 2 ∧
        ∀ m, HasDerivAt (fun s => ampLp (weightAmp (labelWeight m) (L • f s)))
          (ampLp (weightAmp (labelWeight m) (F (hf t)))) t := by
  let W := weightAmp (labelWeight 2)
  let price (f : Amp) := normAmp (W f)
  let clip (a : ℝ) := max 0 (min 1 (2 - 2*a))
  let G : ∀ {f : Amp}, Amplitude f → Amp := fun {f} hf => clip (price f) • F hf
  have hL₀ := zero_lt_one.trans_le hL
  have hClip₀ (a : ℝ) : 0 ≤ clip a := le_max_left _ _
  have hClip₁ (a : ℝ) : clip a ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hClipZero {a : ℝ} (ha : 1 ≤ a) : clip a = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hClipOne {a : ℝ} (ha : a ≤ 1 / 2) : clip a = 1 := by
    dsimp only [clip]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hClipDiff (a b : ℝ) : |clip a - clip b| ≤ 2 * |a-b| := by
    dsimp only [clip]
    have hMax := abs_max_sub_max_le_max (0 : ℝ) (min 1 (2-2*a)) 0 (min 1 (2-2*b))
    have hMin := abs_min_sub_min_le_max (1 : ℝ) (2-2*a) 1 (2-2*b)
    simp only [sub_self, abs_zero] at hMax hMin
    rw [max_eq_right (abs_nonneg (min 1 (2-2*a) - min 1 (2-2*b)))] at hMax
    rw [max_eq_right (abs_nonneg (2-2*a - (2-2*b)))] at hMin
    refine (hMax.trans hMin).trans_eq ?_
    rw [show 2-2*a-(2-2*b) = -2*(a-b) by ring, abs_mul]
    norm_num
  have hZero (m : ℕ) : Amplitude (weightAmp (labelWeight m) (0 : Amp)) := by
    rw [boundedArc_weight_zero]
    exact zero_amplitude
  let P₀ := price (F zero_amplitude)
  have hP₀ : 0 ≤ P₀ := Real.sqrt_nonneg _
  have hBound {d K : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K)
      (hLipD : ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        (∀ m, Amplitude (weightAmp (labelWeight m) g)) → price f ≤ d → price g ≤ d →
        price (F hf - F hg) ≤ K * price (f - g))
      {f : Amp} (hf : Amplitude f) (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f))
      (hfD : price f ≤ d) : price (F hf) ≤ K*d + P₀ := by
    have h0 : price (0 : Amp) ≤ d := by simpa only [price, W, boundedArc_weight_zero, normAmp_zero] using hd
    have hDiff := hLipD hf zero_amplitude hfW hZero hfD h0
    rw [sub_zero] at hDiff
    have hfV := (hF hf hfW).2.1 2
    have h0V := (hF zero_amplitude hZero).2.1 2
    have hTri := normAmp_add_bound (amplitude_sub hfV h0V) h0V
    rw [sub_add_cancel, ← weightAmp_sub] at hTri
    exact hTri.trans (add_le_add (hDiff.trans (mul_le_mul_of_nonneg_left hfD hK)) le_rfl)
  obtain ⟨K₁, hK₁, hLip₁⟩ := hLip 1 one_pos
  let M := K₁*1 + P₀
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let ε := 2 * (M+1)
  let d := ε+1
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨K, hK, hLipD⟩ := hLip d hd
  have hG {f : Amp} (hf : Amplitude f) (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
      Amplitude (G hf) ∧ (∀ m, Amplitude (weightAmp (labelWeight m) (G hf))) ∧
      (∀ᵐ p ∂volume, B < ‖p‖ → G hf p = 0) := by
    obtain ⟨hA, hW, hSupp⟩ := hF hf hfW
    refine ⟨line_valid hA _, fun m => ?_, ?_⟩
    · dsimp only [G]
      rw [weightAmp_real_smul]
      exact line_valid (hW m) _
    · filter_upwards [hSupp] with p hp hLarge
      simp only [G, Pi.smul_apply, hp hLarge, smul_zero]
  have hGSize {f : Amp} (hf : Amplitude f) (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f))
      (_ : price f ≤ d) : price (G hf) ≤ L * (ε / 2) := by
    have hMε : M ≤ L * (ε/2) := by
      calc
        M ≤ M+1 := le_add_of_nonneg_right zero_le_one
        _ = ε/2 := by dsimp only [ε]; ring
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hL
    apply le_trans _ hMε
    by_cases hfN : price f ≤ 1
    · unfold price G W
      rw [weightAmp_real_smul, normAmp_real_smul _ ((hF hf hfW).2.1 2), abs_of_nonneg (hClip₀ _)]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hClip₁ _)).trans
        (hBound zero_le_one hK₁ hLip₁ hf hfW hfN)
    · simp only [G, hClipZero (le_of_not_ge hfN), zero_smul, price, W, boundedArc_weight_zero, normAmp_zero]
      exact hM
  let P := K*d + P₀
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hGLip {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
      (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f))
      (hgW : ∀ m, Amplitude (weightAmp (labelWeight m) g))
      (hfD : price f ≤ d) (hgD : price g ≤ d) : price (G hf - G hg) ≤ (K+2*P) * price (f-g) := by
    have hPriceDiff : |price f - price g| ≤ price (f-g) := by
      unfold price W
      rw [weightAmp_sub, ← ampLp_norm (hfW 2), ← ampLp_norm (hgW 2),
        ← ampLp_norm (amplitude_sub (hfW 2) (hgW 2)), ampLp_sub (hfW 2) (hgW 2)]
      exact abs_norm_sub_norm_le _ _
    have hCoeffDiff := (hClipDiff (price f) (price g)).trans
      (mul_le_mul_of_nonneg_left hPriceDiff (by norm_num))
    have hCoeff : |clip (price f)| ≤ 1 := by rw [abs_of_nonneg (hClip₀ _)]; exact hClip₁ _
    simpa only [one_mul] using arc_weighted_smul_sub 2 ((hF hf hfW).2.1 2) ((hF hg hgW).2.1 2)
      hCoeff (hBound hd.le hK hLipD hg hgW hgD) hCoeffDiff (hLipD hf hg hfW hgW hfD hgD)
  obtain ⟨f, hf, hStart, hW, hPath⟩ := newton_arc_flow 2 hε
    (show 0 ≤ K+2*P by positivity) hB hL G hG hGSize hGLip hx hw
    (show price x + ε ≤ d by dsimp only [d]; linarith only [hX])
  refine ⟨f, hf, hStart, hW, fun t ht => ?_⟩
  let q (s : ℝ) := W (L • f s)
  have hq (s : ℝ) : Amplitude (q s) := by
    dsimp only [q, W]
    rw [weightAmp_real_smul]
    exact line_valid (hW s 2) _
  have hGrowth := opening_interval_motion (S := univ) MeasurableSet.univ hq
    (abs_le.mpr ht) (div_nonneg hL₀.le (by norm_num : (0 : ℝ) ≤ 4))
    (f := q) ?_
  · have hqNorm (s : ℝ) : normAmp (q s) = L * price (f s) := by
      dsimp only [q, price, W]
      rw [weightAmp_real_smul, normAmp_real_smul _ (hW s 2), abs_of_pos hL₀]
    simp only [indicator_univ, hqNorm, hStart] at hGrowth
    have hHalf : price (f t) ≤ 1 / 2 := by
      apply le_of_mul_le_mul_left _ hL₀
      linarith only [hGrowth, mul_le_mul_of_nonneg_left hX hL₀.le]
    refine ⟨hHalf, fun m => ?_⟩
    have hDeriv := (hPath t ht).2.2 m
    have hGOriginal : G (hf t) = F (hf t) := by
      dsimp only [G]
      rw [hClipOne hHalf, one_smul]
    rwa [hGOriginal] at hDeriv
  · intro s hs
    have hs' := uIcc_subset_Icc (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) ht hs
    have hDeriv := (hPath s hs').2.2 2
    have hg := (hG (hf s) (hW s)).2.1 2
    by_cases hInside : price (f s) ≤ 1
    · obtain ⟨u, hu, ⟨m, hm⟩, hForcing⟩ := hSize (hf s) (hW s) hInside
      let a := clip (price (f s))
      refine ⟨W (G (hf s)), a • W u, hg, line_valid hu a, hDeriv,
        ⟨fun k => (a / L) * m k, ?_⟩, ?_⟩
      · filter_upwards [hm] with k hk
        funext j
        simp only [W, q, G, weightAmp, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_div, hk]
        change (labelWeight 2 k : ℂ) * (a * (u k j + Complex.I * ((m k : ℂ) * f s k j))) = _
        field_simp [show (L : ℂ) ≠ 0 by exact_mod_cast hL₀.ne']
      · rw [indicator_univ, normAmp_real_smul _ hu, abs_of_nonneg (hClip₀ _)]
        exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hClip₁ _)).trans hForcing
    · refine ⟨W (G (hf s)), 0, hg, zero_amplitude, hDeriv, ⟨fun _ => 0, ?_⟩, ?_⟩
      · exact Eventually.of_forall fun k => by
          simp only [W, G, hClipZero (le_of_not_ge hInside), zero_smul, boundedArc_weight_zero,
            Complex.ofReal_zero, Pi.zero_apply, smul_zero, add_zero]
      · simp only [indicator_univ, normAmp_zero]
        positivity

end QG.Scalar.Dynamics.Einstein
