import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Boson.LegActions
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Countable annular tests for the dilated physical incident ball. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson

open private annular_const_smul amp_zero_of_annular_tests
  from QG.Scalar.Fields.Reconstruction.ReadingBasis

set_option autoImplicit false

private theorem exists_countable_annular_tests :
    ∃ G : Set Amp, G.Countable ∧ (∀ g ∈ G, Annular g) ∧
      ∀ y : Amp, Amplitude y → 0 < normAmp y →
        ∃ g ∈ G, (pairAmp y g).re ≠ 0 := by
  classical
  let : IsSeparable (volume : Measure Space3) := isSeparable_of_sigmaFinite _
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  let S := ampLp '' {g : Amp | Annular g}
  obtain ⟨D, hD, hDS, hSD⟩ := TopologicalSpace.exists_countable_dense_subset S
  have hRep (w : D) : ∃ g, Annular g ∧ ampLp g = w.val := hDS w.property
  choose g hg hEq using hRep
  let G : Set Amp := range g
  let : Countable D := hD.to_subtype
  refine ⟨G, countable_range g, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact hg w
  · intro y hy hyPos
    by_contra! hZero
    let P : RealFrameAmbient → ℝ := fun w => (⟪w, ampLp y⟫_ℂ).re
    have hCont : Continuous P :=
      Complex.continuous_re.comp (continuous_id.inner (𝕜 := ℂ) continuous_const)
    have hDP : D ⊆ {w | P w = 0} := by
      intro w hw
      let u : D := ⟨w, hw⟩
      have h := hZero (g u) ⟨u, rfl⟩
      change P u.val = 0
      rw [← hEq u]
      change (⟪ampLp (g u), ampLp y⟫_ℂ).re = 0
      rw [ampLp_inner (hg u).1 hy, ← pair_conj y (g u), Complex.conj_re]
      exact h
    have hAll : ∀ b, Annular b → (pairAmp b y).re = 0 := by
      intro b hb
      have h := closure_minimal hDP (isClosed_eq hCont continuous_const)
        (hSD (show ampLp b ∈ S from ⟨b, hb, rfl⟩))
      change (⟪ampLp b, ampLp y⟫_ℂ).re = 0 at h
      rwa [ampLp_inner hb.1 hy] at h
    have hLp := (ampLp_congr hy zero_amplitude (amp_zero_of_annular_tests hy hAll)).trans
      ampLp_zero
    rw [← ampLp_norm hy, hLp, norm_zero] at hyPos
    exact (lt_irrefl 0) hyPos

private theorem annular_toEnergy (c : Constants) {g : Amp} (hg : Annular g) :
    Annular (toEnergy c g) := by
  obtain ⟨hgA, hgSmooth, a, b, ha, hab, hgZero⟩ := hg
  let w (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  have hZero (k : Space3) (hk : ‖k‖ ∉ Icc a b) : toEnergy c g k = 0 := by
    change w k • g k = 0
    rw [hgZero k hk, smul_zero]
  have hSmooth (i : Component) (m : ℕ) : ContDiff ℝ m (fun k => toEnergy c g k i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : Space3) ha] with p hp
      exact congrFun (hZero p (fun h => (mem_ball_zero_iff.mp hp).not_ge h.1)) i
    · have hw : ContDiffAt ℝ m w k :=
        (contDiffAt_const.mul (contDiffAt_norm ℝ hk)).sqrt
          (mul_ne_zero c.quantum.ne' (norm_ne_zero_iff.mpr hk))
      change ContDiffAt ℝ m (fun p => w p • g p i) k
      exact hw.smul (hgSmooth i m).contDiffAt
  refine ⟨⟨fun i => (hSmooth i 0).continuous.memLp_of_hasCompactSupport ?_, ?_⟩,
    hSmooth, a, b, ha, hab, hZero⟩
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
    intro k hk
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hk
    exact congrFun (hZero k (fun h => hk.not_ge h.2)) i
  · exact hgA.2.mono fun k hk => screen_smul (w k : ℂ) hk

private theorem pair_toEnergy_left (c : Constants) (f g : Amp) :
    pairAmp (toEnergy c f) g = pairAmp f (toEnergy c g) := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => ?_
  simp only [toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

private theorem toEnergy_norm_pos (c : Constants) {y g : Amp} (hg : Annular g)
    (hPair : (pairAmp y g).re ≠ 0) : 0 < normAmp (toEnergy c g) := by
  rw [← ampLp_norm (annular_toEnergy c hg).1, norm_pos_iff]
  intro hLp
  have hWeighted : toEnergy c g =ᵐ[volume] 0 := by
    refine (frameRep_ampLp (annular_toEnergy c hg).1).symm.trans ?_
    rw [hLp]
    exact realFrame_rep_zero
  have hZero : g =ᵐ[volume] 0 := by
    filter_upwards [hWeighted, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hz hk
    have hw := (Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))).ne'
    change Real.sqrt (c.hbar * ‖k‖) • g k = 0 at hz
    exact (smul_eq_zero.mp hz).resolve_left hw
  apply hPair
  rw [realFrame_pair_congr EventuallyEq.rfl hZero]
  simp [pairAmp]

/-- Normalizing the energy-weighted test converts a real energy
pairing to the ordinary pairing of two dilated labels. The scale
factor is positive and independent of both the label and dilation. -/
theorem newton_hit_units (c : Constants) {G : Set Amp}
    (hCount : G.Countable) (hAnnular : ∀ g ∈ G, Annular g) :
    ∃ E : Set Amp, E.Countable ∧
      (∀ e ∈ E, Annular e ∧ pairAmp e e = 1) ∧
      ∀ g ∈ G, ∀ {y : Amp}, (pairAmp y g).re ≠ 0 →
        ∃ e ∈ E, ∃ d > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ f : Amp,
          |(pairAmp (dilate L f) (dilate L e)).re| =
            d * |(pairAmp (toEnergy c f) g).re| := by
  let normalize (g : Amp) := ((normAmp (toEnergy c g) : ℂ)⁻¹) • toEnergy c g
  let E := normalize '' {g ∈ G | 0 < normAmp (toEnergy c g)}
  refine ⟨E, (hCount.mono fun _ h => h.1).image _, ?_, ?_⟩
  · rintro _ ⟨g, ⟨hg, hw⟩, rfl⟩
    have hEnergy := annular_toEnergy c (hAnnular g hg)
    have hMode : Annular (normalize g) := annular_const_smul _ hEnergy
    refine ⟨hMode, ?_⟩
    have hUnit : normAmp (normalize g) = 1 := by
      rw [← ampLp_norm hMode.1]
      change ‖ampLp (((normAmp (toEnergy c g) : ℂ)⁻¹) • toEnergy c g)‖ = 1
      rw [ampLp_smul _ hEnergy.1, norm_smul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), ampLp_norm hEnergy.1,
        inv_mul_cancel₀ hw.ne']
    rw [pair_norm_sq hMode.1, hUnit]
    simp
  · intro g hg y hPair
    have hw := toEnergy_norm_pos c (hAnnular g hg) hPair
    refine ⟨normalize g, ⟨g, ⟨hg, hw⟩, rfl⟩, _, inv_pos.mpr hw, ?_⟩
    intro L hL f
    rw [dilate_pair hL]
    change |(pairAmp f (((normAmp (toEnergy c g) : ℂ)⁻¹) • toEnergy c g)).re| = _
    rw [pair_smul_right, ← pair_toEnergy_left, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul,
      abs_of_pos (inv_pos.mpr hw)]

/-- A countable family of unit annular modes tests every nonzero physical
energy amplitude on a norm neighbourhood with a scale-independent margin. -/
theorem newton_hit_modes (c : Constants) :
    ∃ E : Set Amp, E.Countable ∧
      (∀ e ∈ E, Annular e ∧ pairAmp e e = 1) ∧
      ∀ y : Amp, Amplitude y → 0 < normAmp y →
        ∃ e ∈ E, ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ),
          ∀ f : Amp, Amplitude f → Amplitude (toEnergy c f) →
            normAmp (toEnergy c f - y) ≤ η →
            ∀ L : ℝ, 0 < L →
              δ ≤ |(pairAmp (dilate L f) (dilate L e)).re| := by
  obtain ⟨G, hCount, hAnnular, hTests⟩ := exists_countable_annular_tests
  obtain ⟨E,hE,modes,units⟩ := newton_hit_units c hCount hAnnular
  refine ⟨E,hE,modes,?_⟩
  intro y hy hyPos
  obtain ⟨g, hg, hPair⟩ := hTests y hy hyPos
  have hgA := (hAnnular g hg).1
  obtain ⟨e,he,d,hd,unit⟩ := units g hg hPair
  have hgPos : 0 < normAmp g := by
    by_contra! h
    have hBound := pair_bound hy hgA
    have hRe := (Complex.abs_re_le_norm (pairAmp y g)).trans hBound
    exact (not_lt_of_ge (hRe.trans (mul_nonpos_of_nonneg_of_nonpos hyPos.le h)))
      (abs_pos.mpr hPair)
  let a := |(pairAmp y g).re|
  have ha : 0 < a := abs_pos.mpr hPair
  let η := a / (2 * normAmp g)
  have hη : 0 < η := div_pos ha (mul_pos two_pos hgPos)
  refine ⟨e, he, d * (a / 2), mul_pos hd (half_pos ha), η, hη, ?_⟩
  intro f _ hf hClose L hL
  have hDiff : pairAmp (toEnergy c f - y) g = pairAmp (toEnergy c f) g - pairAmp y g := by
    rw [← ampLp_inner (amplitude_sub hf hy) hgA, ampLp_sub hf hy,
      inner_sub_left, ampLp_inner hf hgA, ampLp_inner hy hgA]
  have hErr : |(pairAmp (toEnergy c f) g).re - (pairAmp y g).re| ≤ a / 2 := by
    rw [← Complex.sub_re, ← hDiff]
    calc
      _ ≤ ‖pairAmp (toEnergy c f - y) g‖ := Complex.abs_re_le_norm _
      _ ≤ normAmp (toEnergy c f - y) * normAmp g := pair_bound (amplitude_sub hf hy) hgA
      _ ≤ η * normAmp g := mul_le_mul_of_nonneg_right hClose hgPos.le
      _ = a / 2 := by dsimp [η]; field_simp [hgPos.ne']
  have hMargin : a / 2 ≤ |(pairAmp (toEnergy c f) g).re| := by
    have hTriangle := abs_add_le ((pairAmp (toEnergy c f) g).re)
      (-((pairAmp (toEnergy c f) g).re - (pairAmp y g).re))
    rw [neg_sub, add_sub_cancel, abs_sub_comm (pairAmp y g).re] at hTriangle
    change a ≤ _ at hTriangle
    linarith only [hTriangle, hErr]
  rw [unit hL f]
  exact mul_le_mul_of_nonneg_left hMargin hd.le

end QG.Scalar.Laboratory
