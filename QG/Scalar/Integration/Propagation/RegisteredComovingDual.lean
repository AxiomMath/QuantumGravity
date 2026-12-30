import QG.Boson.LabelBounds
import QG.Boson.White
import QG.ScalarModel.Amplitudes

/-! The real-frame graph pairing bounds the full weighted Fourier amplitude. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson

set_option autoImplicit false

private theorem bounded_weight_realSection {f : Amp} (hf : RealSection f)
    {t : Space3 → ℝ} (ht : Measurable t) (heven : ∀ k, t (-k) = t k)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ k, |t k| ≤ M) :
    RealSection (weightAmp t f) := by
  refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
  · refine ((hf.1.1 a).const_mul (M : ℂ)).mono
      (ht.complex_ofReal.aestronglyMeasurable.mul (hf.1.1 a).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    change ‖(t k : ℂ) * f k a‖ ≤ ‖(M : ℂ) * f k a‖
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM] using
      mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg (f k a))
  · filter_upwards [hf.1.2] with k hk using screen_smul (t k : ℂ) hk
  · filter_upwards [hf.2] with k hk
    funext a
    simpa only [realMate, weightAmp, Pi.smul_apply, smul_eq_mul, heven, map_mul,
      Complex.conj_ofReal, congrFun hk a] using
      congrArg (fun z : ℂ => (t k : ℂ) * z) (congrFun hk a)

private theorem pairAmp_self_integral (f : Amp) :
    (pairAmp f f).re = ∫ k, ScalarModel.sq f k := by
  have he : pairAmp f f = ∫ k, (ScalarModel.sq f k : ℂ) := by
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      simp only [ScalarModel.sq, Complex.ofReal_sum, Complex.ofReal_pow, Complex.conj_mul']
  rw [he, integral_complex_ofReal, Complex.ofReal_re]

/-- A bound on the real-frame graph of the full polynomial label weight gives
the same bound on the weighted configuration in Fourier Lebesgue L². -/
theorem weighted_dual (m : ℕ) (w : realFrameSpace) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u d : realFrameSpace,
      frameRep d =ᵐ[volume] weightAmp (labelWeight m) (frameRep u) →
      |⟪w, d⟫_ℝ| ≤ C * ‖u‖) :
    Amplitude (weightAmp (labelWeight m) (configuration w)) ∧
      normAmp (weightAmp (labelWeight m) (configuration w)) ≤ C := by
  classical
  let χ := labelWeight m
  let E (N : ℕ) : Set Space3 := {k | χ k ≤ (N : ℝ)}
  let t (N : ℕ) := (E N).indicator χ
  let f := weightAmp χ (configuration w)
  have hχ : Measurable χ := LabelBounds.measurable_labelWeight m
  have hχ₀ (k : Space3) : 0 ≤ χ k := by
    dsimp only [χ, labelWeight]
    positivity
  have hE (N : ℕ) : MeasurableSet (E N) := measurableSet_le hχ measurable_const
  have ht (N : ℕ) : Measurable (t N) := hχ.indicator (hE N)
  have ht_even (N : ℕ) (k : Space3) : t N (-k) = t N k := by
    have hk : χ (-k) = χ k := by simp only [χ, labelWeight, norm_neg]
    by_cases he : k ∈ E N
    · have hneg : -k ∈ E N := by simpa only [E, mem_ofPred_eq, hk] using he
      simp only [t, indicator_of_mem he, indicator_of_mem hneg, hk]
    · have hneg : -k ∉ E N := by simpa only [E, mem_ofPred_eq, hk] using he
      simp only [t, indicator_of_notMem he, indicator_of_notMem hneg]
  have ht_bound (N : ℕ) (k : Space3) : |t N k| ≤ (N : ℝ) := by
    by_cases hk : k ∈ E N
    · simpa only [t, indicator_of_mem hk, abs_of_nonneg (hχ₀ k)] using
        (show χ k ≤ (N : ℝ) from hk)
    · simp only [t, indicator_of_notMem hk, abs_zero, Nat.cast_nonneg]
  have hsq₀ (g : Amp) (k : Space3) : 0 ≤ ScalarModel.sq g k :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htest (N : ℕ) : Integrable ((E N).indicator (ScalarModel.sq f)) ∧
      (∫ k, (E N).indicator (ScalarModel.sq f) k) ≤ C ^ 2 := by
    let g := weightAmp (t N) (frameRep w)
    let b := weightAmp (fun k => t N k ^ 2) (frameRep w)
    have hg : RealSection g :=
      bounded_weight_realSection (frameRep_real w) (ht N) (ht_even N)
        (Nat.cast_nonneg N) (ht_bound N)
    have hb : RealSection b := by
      refine bounded_weight_realSection (frameRep_real w) ((ht N).pow_const 2)
        (fun k => congrArg (fun x : ℝ => x ^ 2) (ht_even N k))
        (sq_nonneg (N : ℝ)) (fun k => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (by
        simpa only [abs_of_nonneg (show 0 ≤ (N : ℝ) from Nat.cast_nonneg N)] using ht_bound N k)
    let u := realFrameOfAmp g hg
    let d := realFrameOfAmp b hb
    have hu : frameRep u =ᵐ[volume] g := realFrameOfAmp_rep _ _
    have hd : frameRep d =ᵐ[volume] b := realFrameOfAmp_rep _ _
    have hgraph : frameRep d =ᵐ[volume] weightAmp χ (frameRep u) := by
      filter_upwards [hu, hd] with k hku hkd
      rw [hkd]
      funext a
      by_cases hk : k ∈ E N
      · simp only [g, b, weightAmp, hku, t, indicator_of_mem hk, Pi.smul_apply, smul_eq_mul,
          pow_two, Complex.ofReal_mul, mul_assoc]
      · simp [g, b, weightAmp, hku, t, hk]
    have hpair : pairAmp (frameRep w) b = pairAmp g g := by
      apply integral_congr_ae
      refine ae_of_all _ fun k => Finset.sum_congr rfl fun a _ => ?_
      simp only [g, b, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_pow,
        map_mul, Complex.conj_ofReal]
      ring
    have hinner : ⟪w, d⟫_ℝ = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, realFrame_inner_rep w d, realFrame_inner_rep u u,
        realFrame_pair_congr EventuallyEq.rfl hd, realFrame_pair_congr hu hu, hpair]
    have hnorm : ‖u‖ ≤ C := by
      have htest := h u d hgraph
      rw [hinner, abs_of_nonneg (sq_nonneg _)] at htest
      by_cases hz : ‖u‖ = 0
      · simpa only [hz] using hC
      · exact le_of_mul_le_mul_right (by simpa only [pow_two] using htest)
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    have hsq : ScalarModel.sq g = (E N).indicator (ScalarModel.sq f) := by
      funext k
      by_cases hk : k ∈ E N
      · rw [indicator_of_mem hk]
        apply Finset.sum_congr rfl
        intro a _
        have hcfg : ‖configuration w k a‖ = ‖frameRep w k a‖ := by
          by_cases ha : a = sc <;> simp [configuration, undoScalar, ha]
        simp only [f, g, weightAmp, t, indicator_of_mem hk, Pi.smul_apply, norm_smul, hcfg]
      · simp [g, t, hk, weightAmp, ScalarModel.sq]
    refine ⟨?_, ?_⟩
    · rw [← hsq]
      exact integrable_finsetSum _ fun a _ => (hg.1.1 a).integrable_norm_pow (by decide)
    calc
      (∫ k, (E N).indicator (ScalarModel.sq f) k) = ‖u‖ ^ 2 := by
        rw [← hsq, ← pairAmp_self_integral, ← real_inner_self_eq_norm_sq,
          realFrame_inner_rep, realFrame_pair_congr hu hu]
      _ ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hf_meas (a : Component) : AEStronglyMeasurable (fun k => f k a) volume :=
    hχ.complex_ofReal.aestronglyMeasurable.mul ((config_valid w).1 a).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (ScalarModel.sq f) volume := by
    convert Finset.aestronglyMeasurable_sum Finset.univ
      (fun a _ => (hf_meas a).norm.pow 2) using 1
    funext k
    simp only [ScalarModel.sq, Finset.sum_apply, Pi.pow_apply]
  let F (N : ℕ) (k : Space3) := ENNReal.ofReal ((E N).indicator (ScalarModel.sq f) k)
  have hF (N : ℕ) : AEMeasurable (F N) volume :=
    (hmeas.indicator (hE N)).aemeasurable.ennreal_ofReal
  have hFmono : ∀ᵐ k ∂volume, Monotone (fun N => F N k) := ae_of_all _ fun k i j hij => by
    by_cases hi : k ∈ E i
    · have hj : k ∈ E j := (show χ k ≤ (i : ℝ) from hi).trans (Nat.cast_le.mpr hij)
      simp only [F, indicator_of_mem hi, indicator_of_mem hj, le_refl]
    · simp only [F, indicator_of_notMem hi, ENNReal.ofReal_zero, zero_le]
  have hsup (k : Space3) : (⨆ N, F N k) = ENNReal.ofReal (ScalarModel.sq f k) := by
    apply le_antisymm
    · apply iSup_le
      intro N
      by_cases hk : k ∈ E N <;> simp [F, hk]
    · obtain ⟨N, hN⟩ := exists_nat_gt (χ k)
      have hk : k ∈ E N := hN.le
      exact le_iSup_of_le N (by simp only [F, indicator_of_mem hk, le_refl])
  have hFin : (∫⁻ k, ENNReal.ofReal (ScalarModel.sq f k)) ≤ ENNReal.ofReal (C ^ 2) := by
    simp_rw [← hsup]
    rw [lintegral_iSup' hF hFmono]
    apply iSup_le
    intro N
    have hnonneg : 0 ≤ᵐ[volume] (E N).indicator (ScalarModel.sq f) :=
      ae_of_all _ fun k => by
        by_cases hk : k ∈ E N <;> simp [hk, hsq₀]
    change (∫⁻ k, ENNReal.ofReal ((E N).indicator (ScalarModel.sq f) k)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (htest N).1 hnonneg]
    exact ENNReal.ofReal_le_ofReal (htest N).2
  have hInt : Integrable (ScalarModel.sq f) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas (ae_of_all _ (hsq₀ f))).mp
      (hFin.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm (hf_meas a)).2
    refine hInt.mono' ((hf_meas a).norm.pow 2) (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun b _ => sq_nonneg ‖f k b‖) (Finset.mem_univ a)
  · filter_upwards [(config_valid w).2] with k hk using screen_smul (χ k : ℂ) hk
  · have hle : (∫ k, ScalarModel.sq f k) ≤ C ^ 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (hsq₀ f))] at hFin
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hFin
    change normAmp f ≤ C
    rw [normAmp, pairAmp_self_integral]
    exact (Real.sqrt_le_iff).2 ⟨hC, hle⟩

end QG.Scalar.Integration.RegisteredQuiet
