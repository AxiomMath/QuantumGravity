import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxEntranceRadialMoments

/-! Smooth independent translations give every ordinary Fourier price. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal ContDiff InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private shiftedNormMoment_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxEntranceRadialMoments

set_option maxHeartbeats 1100000

/-- A function of the translated phase and the translated spatial
envelope, smooth in the original weighted source space. -/
def HasSmoothEnvelopeOrbit (s : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ModeDensity) : Prop :=
  ∃ F : (ℝ × Space3) → HarmonicLp p, ContDiff ℝ (∞ : ℕ∞ω) F ∧
    ∀ x l, sourceDensity s (F x) l =ᵐ[volume] envelopeTranslateModes x f l

private theorem auxModeWeight_le_ordinary_powers (m : ℕ) (l : ℤ) (k : Space3) :
    auxModeWeight m l k ≤ (4 : ℝ)^m * (1 + |(l : ℝ)|^(2*m) + ‖k‖^(2*m)) := by
  let a : ℝ := |(l : ℝ)|
  let b : ℝ := ‖k‖
  let u := max 1 (max a b)
  have hu : 1 ≤ u := le_max_left _ _
  have h₀ : 0 ≤ u := zero_le_one.trans hu
  have ha : a ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have hb : b ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  have hAs := pow_le_pow_left₀ (abs_nonneg (l : ℝ)) ha 2
  rw [sq_abs] at hAs
  have hBs := pow_le_pow_left₀ (norm_nonneg k) hb 2
  have hUs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hu 2
  have hA : Real.sqrt (1 + (l : ℝ)^2) ≤ 2*u :=
    (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have hB : bracket k ≤ 2*u := by
    unfold bracket
    exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have hPow : u^(2*m) ≤ 1 + a^(2*m) + b^(2*m) := by
    have hA₀ := pow_nonneg (abs_nonneg (l : ℝ)) (2*m)
    have hB₀ := pow_nonneg (norm_nonneg k) (2*m)
    rcases max_choice (1 : ℝ) (max a b) with h | h
    · change u = 1 at h
      rw [h, one_pow]
      linarith
    · change u = max a b at h
      rcases max_choice a b with h' | h'
      · rw [h, h']
        linarith
      · rw [h, h']
        linarith
  unfold auxModeWeight
  calc
    _ ≤ ((2*u)*(2*u))^m := pow_le_pow_left₀ (by unfold bracket; positivity)
      (mul_le_mul hA hB (by unfold bracket; positivity) (by positivity)) _
    _ = (4 : ℝ)^m * u^(2*m) := by
      rw [show (2*u)*(2*u) = 4*u^2 by ring, mul_pow, pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)

private theorem harmonic_prices_of_shift {s : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ModeDensity} (h : HasSmoothEnvelopeOrbit s p f) :
    ∀ n,
      (∑' l : ℤ, eLpNorm (fun k => (l : ℂ)^n * weightedMode s f l k) p volume) < ⊤ ∧
      (∑' l : ℤ, eLpNorm (fun k => (‖k‖ : ℂ)^n * weightedMode s f l k) p volume) < ⊤ := by
  obtain ⟨F,hF,hRep⟩ := h
  let g := weightedMode s f
  have hWeighted (x : ℝ × Space3) (l : ℤ) :
      (F x l : Space3 → ℂ) =ᵐ[volume] fun k =>
        cis ((l : ℝ) * x.1 + ⟪k,x.2⟫_ℝ) * g l k := by
    filter_upwards [hRep x l] with k hk
    rw [← congrFun (weightedMode_sourceDensity s (F x) l) k]
    unfold weightedMode g
    rw [hk]
    unfold envelopeTranslateModes weightedMode
    ring
  have hAng := harmonic_frequency_moment_of_smooth_orbit
    (hF.comp (contDiff_id.prodMk contDiff_const))
    (fun l => measurable_const (a := (l : ℝ))) (f := g)
    (fun t l => by simpa only [inner_zero_right,add_zero,Function.comp_apply,id_eq] using hWeighted (t,0) l)
  have hAxis (i : Axis) (n : ℕ) :
      (∑' l : ℤ, eLpNorm (fun k : Space3 => (k i : ℂ)^n * g l k) p volume) < ⊤ := by
    have hPath : ContDiff ℝ (∞ : ℕ∞ω) (fun t : ℝ => ((0 : ℝ), t • axis i)) :=
      contDiff_const.prodMk (contDiff_id.smul contDiff_const)
    have hMeas (l : ℤ) : Measurable (fun k : Space3 => k i) :=
      (EuclideanSpace.proj i).continuous.measurable
    refine harmonic_frequency_moment_of_smooth_orbit (hF.comp hPath) hMeas (f := g) ?_ n
    intro t l
    change (F (0,t • axis i) l : Space3 → ℂ) =ᵐ[volume] fun k => cis (k i * t) * g l k
    simpa only [mul_zero,zero_add,real_inner_smul_right,axis,EuclideanSpace.inner_single_right,
      conj_trivial,one_mul,mul_one,mul_comm t] using hWeighted (0,t • axis i) l
  have hg (l : ℤ) : AEStronglyMeasurable (g l) volume := by
    apply (Lp.aestronglyMeasurable (F (0,0) l)).congr
    simpa [cis] using hWeighted (0,0) l
  intro n
  refine ⟨?_,?_⟩
  · simpa only [Complex.ofReal_intCast] using hAng n
  · have he (k : Space3) (l : ℤ) : shiftedFrequency 0 l k = k := by simp [shiftedFrequency]
    have hShift (i : Axis) :
        (∑' l : ℤ, eLpNorm (fun k => (shiftedFrequency 0 l k i : ℂ)^n * g l k) p volume) < ⊤ := by
      simpa only [he] using hAxis i n
    simpa only [he] using shiftedNormMoment_lt_top (Fact.out : 1 ≤ p) hg hShift

theorem modeSourceNorm_lt_top_of_smoothEnvelopeOrbit {s : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ModeDensity} (hf : ∀ l, AEStronglyMeasurable (f l) volume)
    (h : HasSmoothEnvelopeOrbit s p f) (m : ℕ) : modeSourceNorm m p f < ⊤ := by
  let g := weightedMode s f
  let A (l : ℤ) (k : Space3) := (l : ℂ)^(2*m) * g l k
  let B (l : ℤ) (k : Space3) := (‖k‖ : ℂ)^(2*m) * g l k
  let C : ℝ := 4^m
  have hA (l : ℤ) : AEStronglyMeasurable (A l) volume := by
    change AEStronglyMeasurable ((l : ℂ)^(2*m) • weightedMode s f l) volume
    exact (weightedMode_measurable (hf l)).const_smul _
  have hB (l : ℤ) : AEStronglyMeasurable (B l) volume := by
    have hm : Continuous (fun k : Space3 => (‖k‖ : ℂ)^(2*m)) := by fun_prop
    exact hm.aestronglyMeasurable.mul (weightedMode_measurable (hf l))
  have hw (l : ℤ) (k : Space3) : ‖f l k‖ ≤ ‖g l k‖ := by
    rw [show ‖g l k‖ = _ from norm_weightedMode s f l k]
    unfold auxModeWeight bracket
    have ha : 1 ≤ Real.sqrt (1 + (l : ℝ)^2) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith [sq_nonneg (l : ℝ)])]
      nlinarith [sq_nonneg (l : ℝ)]
    have hb : 1 ≤ Real.sqrt (1 + ‖k‖^2) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith [sq_nonneg ‖k‖])]
      nlinarith [sq_nonneg ‖k‖]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha hb))
  have hLe (l : ℤ) : eLpNorm (weightedMode m f l) p volume ≤
      ‖C‖ₑ * (eLpNorm (g l) p volume + eLpNorm (A l) p volume + eLpNorm (B l) p volume) := by
    calc
      _ ≤ eLpNorm (C • ((fun k => ‖g l k‖) + (fun k => ‖A l k‖) + (fun k => ‖B l k‖))) p volume := by
        apply eLpNorm_mono_real (weightedMode_measurable (hf l))
        intro k
        rw [norm_weightedMode]
        change auxModeWeight m l k * ‖f l k‖ ≤ C * (‖g l k‖ + ‖A l k‖ + ‖B l k‖)
        calc
          _ ≤ (C * (1 + |(l : ℝ)|^(2*m) + ‖k‖^(2*m))) * ‖g l k‖ :=
            mul_le_mul (auxModeWeight_le_ordinary_powers _ _ _) (hw l k) (norm_nonneg _) (by positivity)
          _ = _ := by
            unfold A B
            simp only [norm_mul,norm_pow,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_norm]
            ring
      _ ≤ _ := by
        rw [eLpNorm_const_smul]
        apply mul_le_mul' le_rfl
        let G' (k : Space3) := ‖g l k‖
        let A' (k : Space3) := ‖A l k‖
        let B' (k : Space3) := ‖B l k‖
        calc
          eLpNorm ((G' + A') + B') p volume ≤
              (eLpNorm G' p volume + eLpNorm A' p volume) + eLpNorm B' p volume :=
            (eLpNorm_add_le (f := G' + A') (g := B') (Fact.out : 1 ≤ p)).trans
              (add_le_add (eLpNorm_add_le (f := G') (g := A') (Fact.out : 1 ≤ p)) le_rfl)
          _ = _ := by
            dsimp only [G', A', B']
            rw [eLpNorm_norm _ (weightedMode_measurable (hf l)), eLpNorm_norm _ (hA l), eLpNorm_norm _ (hB l)]
  refine (ENNReal.tsum_le_tsum hLe).trans_lt ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_add]
  have h₀ := (harmonic_prices_of_shift h 0).1
  simp only [pow_zero,one_mul] at h₀
  exact ENNReal.mul_lt_top enorm_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨h₀,(harmonic_prices_of_shift h (2*m)).1⟩,
      (harmonic_prices_of_shift h (2*m)).2⟩)

end QG.Scalar.Geometry.AuxiliaryPrice
