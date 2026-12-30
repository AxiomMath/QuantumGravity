import QG.Scalar.Measurements.Area.Traces.Readback

/-! Compact test functions on the entire positive ray at a fixed launch mark. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff Topology InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null Boson QG.Scalar.Laboratory Cone
open private compact_derivatives from QG.Scalar.Measurements.Area.Focusing.AreaProbe
open private MarkedModeInverse.amplitudeSummable MarkedModeInverse.amplitudeMode
  frameRep_pair from QG.Scalar.Measurements.Area.Focusing.FlatConeSynthesis
open private mode_pairing radialWronskian_eq_interval smoothList_band_order smoothList_mode_data
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private modeAmp_mem synth_pair from QG.Scalar.Measurements.Area.Traces.Modes

structure Test (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  positive : tsupport g ⊆ Ioi 0

set_option maxHeartbeats 800000

variable {g : ℝ → ℝ} {I : Band} {Y : Profile} {c : Constants}

theorem Test.derivative (hg : Test g) : Test (deriv g) :=
  ⟨(contDiff_infty_iff_deriv.mp hg.smooth).2,
    hg.compact.of_isClosed_subset isClosed_closure tsupport_deriv_subset,
    tsupport_deriv_subset.trans hg.positive⟩

theorem Test.band (hg : Test g) (I : Band) :
    ∃ J : Band, I.range ⊆ J.range ∧ tsupport g ⊆ J.range := by
  let K := Icc I.A I.B ∪ tsupport g
  have hK : IsCompact K := isCompact_Icc.union hg.compact
  obtain ⟨hA,hB⟩ := smoothList_band_order I
  have hne : K.Nonempty := ⟨I.A, Or.inl (left_mem_Icc.mpr hB.le)⟩
  obtain ⟨a,ha⟩ := hK.exists_isLeast hne
  obtain ⟨b,hb⟩ := hK.exists_isGreatest hne
  have hpos : 0 < a := ha.1.elim (fun h => hA.trans_le h.1) (fun h => hg.positive h)
  have hab : a ≤ b := ha.2 hb.1
  let J : Band := ⟨b+1,b+1-a/2,by constructor <;> linarith⟩
  have h : K ⊆ J.range := by
    intro t ht
    change b+1-(b+1-a/2) < t ∧ t < b+1+(b+1-a/2)
    constructor <;> linarith [ha.2 ht, hb.2 ht]
  exact ⟨J,fun _ ht => h (.inl (Ioo_subset_Icc_self ht)),fun _ ht => h (.inr ht)⟩

theorem Test.profile (hg : Test g) (I : Band) (j : ModeIndex) :
    ∃ (J : Band) (G : Profile), I.range ⊆ J.range ∧ smoothList G J.range ∧ G j = g := by
  obtain ⟨J,hIJ,hgJ⟩ := hg.band I
  let G : Profile := fun k => if k = j then g else 0
  have he : G j = g := ite_eq_left rfl
  have hz (k : ModeIndex) (h : k ≠ j) : G k = 0 := ite_eq_right h
  refine ⟨J,G,hIJ,⟨⟨tsupport g,hg.compact,hgJ,?_⟩,?_,?_⟩,he⟩
  · intro k
    by_cases h : k = j
    · rw [h,he]
    · simp [hz k h]
  · intro k n
    by_cases h : k = j
    · rw [h,he]
      exact hg.smooth.of_le (by simp)
    · rw [hz k h]
      exact contDiff_const
  · intro n m
    rw [tsum_eq_single j,he]
    · have hi : Integrable (fun r => (iteratedDeriv n g r)^2) := by
        apply ((hg.smooth.continuous_iteratedDeriv n (by simp)).pow 2).integrable_of_hasCompactSupport
        simpa only [pow_two] using
          (compact_derivatives hg.compact n).mul_right (f' := iteratedDeriv n g)
      exact (hi.const_mul (((j.degree:ℝ)+1)^m)).lintegral_lt_top
    · intro k hk
      simp [hz k hk]

private theorem marked_gram {J : Band} {G : Profile} (hY : smoothList Y I.range)
    (hIJ : I.range ⊆ J.range) (hG : smoothList G J.range) (j : ModeIndex) (c : Constants) :
    pairAmp (datum c I Y) (modeAmp c I j (transformShape G j)) =
      2 * modeFourierPair (transformShape Y) (transformShape G) j / c.hbar := by
  have hYJ : smoothList Y J.range := by
    obtain ⟨K,hK,hKI,hS⟩ := hY.1
    exact ⟨⟨K,hK,hKI.trans hIJ,hS⟩,hY.2⟩
  let v := modeAmp c I j (transformShape G j)
  have hv := modeAmp_mem c I j (transformShape G j)
  let u := MarkedModeInverse.amplitudeMode (markedModeInverse c I) (transformShape Y)
  have hu : Summable u := MarkedModeInverse.amplitudeSummable (markedModeInverse c I) hY
  have hp (i : ModeIndex) : ⟪u i, ampLp v⟫_ℂ =
      if i = j then 2 * modeFourierPair (transformShape Y) (transformShape G) i / c.hbar else 0 := by
    change ⟪ampLp (modeAmp c I i (transformShape Y i)), ampLp v⟫_ℂ = _
    rw [ampLp_inner (modeAmp_mem c I i _) hv, ← (markedModeInverse c J).gram hYJ hG i j]
    change pairAmp (modeAmp c I i _) (modeAmp c I j _) =
      pairAmp (modeAmp c J i _) (modeAmp c J j _)
    unfold modeAmp modeScreen
    rw [synth_pair,synth_pair]
  have hs : HasSum (fun i => ⟪u i,ampLp v⟫_ℂ) ⟪∑' i, u i, ampLp v⟫_ℂ := by
    refine (hu.hasSum.inner (𝕜 := ℂ) tendsto_const_nhds).congr' ?_
    exact Eventually.of_forall fun s => sum_inner s u _
  change pairAmp (frameRep (∑' i, u i)) v = _
  rw [← realFrame_pair_congr (Filter.EventuallyEq.rfl) (frameRep_ampLp hv),
    frameRep_pair,← hs.tsum_eq,tsum_eq_single j,hp,ite_eq_left rfl]
  intro i hi
  rw [hp,ite_eq_right hi]

theorem mode_pair {J : Band} {G : Profile} (hY : smoothList Y I.range)
    (hIJ : I.range ⊆ J.range) (hG : smoothList G J.range) (j : ModeIndex) (c : Constants) :
    c.hbar * (pairAmp (datum c I Y) (modeAmp c I j (transformShape G j))).im =
      -(∫ r, Y j r * deriv (G j) r) := by
  have hYJ : smoothList Y J.range := by
    obtain ⟨K,hK,hKI,hS⟩ := hY.1
    exact ⟨⟨K,hK,hKI.trans hIJ,hS⟩,hY.2⟩
  have he := mode_pairing hYJ hG j
  obtain ⟨ha,hb⟩ := smoothList_band_order J
  obtain ⟨hF,hFa,hFb⟩ := smoothList_mode_data hYJ j
  obtain ⟨hD,hDa,hDb⟩ := smoothList_mode_data hG j
  have hc : HasCompactSupport (G j) := by
    obtain ⟨K,hK,_,hS⟩ := hG.1
    exact hK.of_isClosed_subset isClosed_closure (hS j)
  have h₀ := (hF.continuous.mul hD.continuous).integrable_of_hasCompactSupport
    (hc.mul_left (f := Y j)) (μ := volume)
  have h₁ := ((hF.continuous_deriv le_rfl).mul hD.continuous).integrable_of_hasCompactSupport
    (hc.mul_left (f := deriv (Y j))) (μ := volume)
  have h₂ := (hF.continuous.mul (hD.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
    ((show HasCompactSupport (deriv (G j)) by simpa using compact_derivatives hc 1).mul_left (f := Y j)) (μ := volume)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hF.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => (hD.differentiable one_ne_zero x).hasDerivAt) h₂ h₁ h₀
  change Integrable (fun r => deriv (Y j) r * G j r) at h₁
  change Integrable (fun r => Y j r * deriv (G j) r) at h₂
  rw [← radialWronskian_eq_interval ha hb hFa hDa hFb hDb,integral_sub h₁ h₂] at he
  rw [marked_gram hY hIJ hG,Complex.div_ofReal_im,mul_div_cancel₀ _ c.quantum.ne']
  simp only [Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,add_zero,modeFourierPair]
  linarith only [he,hibp]

theorem mode_pair_limit {J : Band} {G : Profile} {z : ℕ → Amp}
    (hY : smoothList Y I.range) (hIJ : I.range ⊆ J.range) (hG : smoothList G J.range)
    (j : ModeIndex) (hz : ∀ n, Annular (z n))
    (h : Tendsto (fun n => ampLp (z n)) atTop (𝓝 (ampLp (datum c I Y)))) :
    Tendsto (fun n => c.hbar * (pairAmp (z n) (modeAmp c I j (transformShape G j))).im)
      atTop (𝓝 (-(∫ r, Y j r * deriv (G j) r))) := by
  have hv := modeAmp_mem c I j (transformShape G j)
  have hp := h.inner (𝕜 := ℂ) (tendsto_const_nhds (x := ampLp (modeAmp c I j (transformShape G j))))
  have hr := (Complex.continuous_im.continuousAt.tendsto.comp hp).const_mul c.hbar
  have hf : Amplitude (datum c I Y) := ((markedModeInverse c I).finite hY).1
  simp only [Function.comp_def,ampLp_inner hf hv,mode_pair hY hIJ hG j c] at hr
  exact hr.congr fun n => by rw [ampLp_inner (hz n).1 hv]

end QG.Scalar.Measurements.Area.Sky
