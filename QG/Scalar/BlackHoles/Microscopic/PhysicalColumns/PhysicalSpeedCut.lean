import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveSupport
import QG.Scalar.Scattering.Delay.DelayFourierLp
import QG.Canonical.BlackHoles.OpticalFourier
import QG.ScalarModel.BlackHoles.Combine

/-! The physical travelling-wave cut. The wave Gram and the delayed
form use the original angular-frequency normalization. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH.Driven
open QG.ScalarModel.BH hiding window
open scoped ComplexConjugate InnerProductSpace FourierTransform ENNReal

namespace QG.Scalar.Microscopic

open private taper_memLp window window_measurable window_norm from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveTimeProjection
open private scale analysis_kernel from QG.Canonical.BlackHoles.OpticalFourier

variable {χ : ℝ → ℝ}

private abbrev complexTaper (χ : ℝ → ℝ) : Wave := fun x => χ x

private theorem physicalTaper_measurable (hχ : positiveBand (complexTaper χ)) :
    Measurable (complexTaper χ) := (hχ.1 0).continuous.measurable

private theorem physicalTaper_bound (hχ : ∀ t, χ t ∈ Icc 0 1) (t : ℝ) :
    ‖complexTaper χ t‖ ≤ 1 := by
  simpa only [complexTaper, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ t).1]
    using (hχ t).2

private theorem taperedIntegrable {w : Wave} {u : LineL2} (hw : HasCompactSupport w)
    (h : MemLp (fun x => w x * (u : LineL2) x) 2 volume) :
    Integrable (fun x => w x * u x) := by
  let K := tsupport w
  have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hw.measure_lt_top⟩
  have hI : IntegrableOn (fun x => w x * u x) K :=
    (h.restrict K).integrable (by norm_num)
  refine ((integrable_indicator_iff hK).2 hI).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx]
    have hzero : w x = 0 := by
      by_contra hz
      exact hx (subset_tsupport _ hz)
    change 0 = w x * u x
    rw [hzero, zero_mul]

private theorem inverseFourier_Bplus (w : Wave) (x : ℝ) :
    (𝓕⁻ w) x = (Real.sqrt (2 * Real.pi) : ℂ) * Bplus w ((2 * Real.pi) * x) := by
  have h := analysis_kernel w (scale * x)
  rw [mul_div_cancel_left₀ _ (show scale ≠ 0 by unfold scale; positivity)] at h
  rw [h, Bplus]
  dsimp only [scale]
  field_simp

/-- The Gram of the exact time-windowed waves is the published delayed
form with the original angular-frequency scaling. This applies to the
full Lebesgue L² space because the taper makes the Fourier input L¹. -/
theorem timeWindow_physical_pair (hc : positiveBand (complexTaper χ))
    (hχ : ∀ t, χ t ∈ Icc 0 1) (b : ℝ) (u v : LineL2) :
    ⟪timeWindow (physicalTaper_measurable hc) (physicalTaper_bound hχ) b u,
      timeWindow (physicalTaper_measurable hc) (physicalTaper_bound hχ) b v⟫_ℂ =
        ∫ t in Ioi b, conj (Bplus (fun k => (χ k : ℂ) * u k) t) *
          Bplus (fun k => (χ k : ℂ) * v k) t := by
  let τ : ℝ := 2 * Real.pi
  have hτ : 0 < τ := by unfold τ; positivity
  let J := Ioi (b / τ)
  let χm := physicalTaper_measurable hc
  let χb := physicalTaper_bound hχ
  let F (z : LineL2) := lineTaper χm χb z
  let g (z : LineL2) : Wave := fun k => (χ k : ℂ) * z k
  let L (z : LineL2) := (𝓕⁻ (F z) : LineL2)
  have hrep (z : LineL2) : (L z : Wave) =ᵐ[volume] 𝓕⁻ (g z) :=
    QG.Scalar.Scattering.fourierInv_Lp_ae
      (taperedIntegrable hc.2.1 (taper_memLp χm χb z)) (taper_memLp χm χb z)
  let K (t : ℝ) := conj (Bplus (g u) t) * Bplus (g v) t
  have hwindow (z : LineL2) :
      (timeWindow χm χb b z : Wave) =ᵐ[volume] fun x => window b x * L z x :=
    lineTaper_ae (window_measurable b) (window_norm b) (L z)
  calc
    _ = ∫ x in J, τ • K (τ * x) := by
      rw [L2.inner_def, ← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards [hwindow u, hwindow v, hrep u, hrep v] with x hu hv hfu hfv
      rw [hu, hv, hfu, hfv]
      by_cases hx : x ∈ J
      · have hxb : x ∈ Ioi (b / (2 * Real.pi)) := hx
        rw [indicator_of_mem hx]
        simp only [window, indicator_of_mem hxb, Pi.one_apply, one_mul]
        rw [RCLike.inner_apply, mul_comm, inverseFourier_Bplus, inverseFourier_Bplus]
        change conj ((Real.sqrt τ : ℂ) * Bplus (g u) (τ * x)) *
          ((Real.sqrt τ : ℂ) * Bplus (g v) (τ * x)) = τ • K (τ * x)
        rw [map_mul, Complex.conj_ofReal]
        have hsq : (Real.sqrt τ : ℂ) * (Real.sqrt τ : ℂ) = (τ : ℂ) := by
          rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hτ.le]
        rw [Complex.real_smul]
        unfold K
        linear_combination
          (conj (Bplus (g u) (τ * x)) * Bplus (g v) (τ * x)) * hsq
      · have hxb : x ∉ Ioi (b / (2 * Real.pi)) := hx
        rw [indicator_of_notMem hx]
        simp only [window, indicator_of_notMem hxb, zero_mul, inner_zero_left]
    _ = ∫ t in Ioi b, K t := by
      rw [integral_smul, integral_comp_mul_left_Ioi' K (b / τ) hτ,
        mul_div_cancel₀ b hτ.ne']

private theorem waveGram_positive (u v : LineL2)
    (hu : ∀ᵐ k ∂volume, k ≤ 0 → u k = 0) :
    waveGram u v = ⟪u, v⟫_ℂ := by
  rw [waveGram, ← integral_indicator measurableSet_Ioi, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with k hk
  by_cases h : k ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem h, RCLike.inner_apply, mul_comm]
  · rw [indicator_of_notMem h, hk (le_of_not_gt h), inner_zero_left]

private abbrev openingSelector (hc : positiveBand (complexTaper χ))
    (hχ : ∀ t, χ t ∈ Icc 0 1) (b : ℝ) :=
  timeSelector (physicalTaper_measurable hc) (physicalTaper_bound hχ) b

private theorem openingSelector_positive (hc : positiveBand (complexTaper χ))
    (hχ : ∀ t, χ t ∈ Icc 0 1) (b : ℝ) (u : LineL2) :
    ∀ᵐ k ∂volume, k ≤ 0 → openingSelector hc hχ b u k = 0 := by
  filter_upwards [timeSelector_taper_supported (physicalTaper_measurable hc)
    (physicalTaper_bound hχ) b u] with k hk hk₀
  apply hk
  by_contra hn
  exact (not_lt_of_ge hk₀) (hc.2.2 (subset_tsupport _ hn))

/-- Representative of the sharp half-threshold cut on valid waves. -/
def physicalSpeedProjection (hc : positiveBand (complexTaper χ))
    (hχ : ∀ t, χ t ∈ Icc 0 1) (b : ℝ) (u : Wave) : Wave := by
  classical
  exact if hu : MemLp u 2 volume then openingSelector hc hχ b (hu.toLp u) else 0

private abbrev positiveWave (f : Wave) :=
  MemLp f 2 volume ∧ ∀ᵐ k ∂volume, k ≤ 0 → f k = 0

private abbrev delayedPair (χ : ℝ → ℝ) (b : ℝ) (f g : Wave) :=
  ∫ t in Ioi b, conj (Bplus (fun k => (χ k : ℂ) * f k) t) *
    Bplus (fun k => (χ k : ℂ) * g k) t

private theorem gram_read {f g : Wave} (hf : positiveWave f) (hg : MemLp g 2 volume) :
    waveGram f g = ⟪hf.1.toLp f, hg.toLp g⟫_ℂ := by
  have hfpos : ∀ᵐ k ∂volume, k ≤ 0 → hf.1.toLp f k = 0 := by
    filter_upwards [hf.1.coeFn_toLp, hf.2] with k he hk hn
    exact he.trans (hk hn)
  rw [← waveGram_positive _ _ hfpos, waveGram, waveGram]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hf.1.coeFn_toLp, ae_restrict_of_ae hg.coeFn_toLp]
    with k h₁ h₂
  rw [h₁, h₂]

private theorem delayedPair_congr {f f' g g' : Wave}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    delayedPair χ b f g = delayedPair χ b f' g' := by
  have hb {a a' : Wave} (h : a =ᵐ[volume] a') (t : ℝ) :
      Bplus (fun k => (χ k : ℂ) * a k) t =
        Bplus (fun k => (χ k : ℂ) * a' k) t := by
    unfold Bplus
    congr 1
    exact integral_congr_ae (h.mono fun k hk => by dsimp only; rw [hk])
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by dsimp only; rw [hb hf, hb hg]

/-- The exact sharp cut satisfies the original delayed-wave test,
including the closed equality fibre and the strictly rejected side. -/
theorem physicalSpeedProjection_speedCut (hc : positiveBand (complexTaper χ))
    (hχ : ∀ t, χ t ∈ Icc 0 1) (b : ℝ) :
    IdleLaw.speedCut χ (Ioi b) (physicalSpeedProjection hc hχ b) := by
  let P := openingSelector hc hχ b
  let Q := physicalSpeedProjection hc hχ b
  let T := timeWindow (physicalTaper_measurable hc) (physicalTaper_bound hχ) b
  let A := speedOperator (physicalTaper_measurable hc) (physicalTaper_bound hχ) b
  have hP := timeSelector_project (physicalTaper_measurable hc) (physicalTaper_bound hχ) b
  have hPA := timeSelector_commutes (physicalTaper_measurable hc) (physicalTaper_bound hχ) b
  have hP₂ (u : LineL2) : P (P u) = P u := DFunLike.congr_fun hP.isIdempotentElem.eq u
  have hQ {f : Wave} (hf : MemLp f 2 volume) : Q f = (P (hf.toLp f) : Wave) := by
    simp only [Q, physicalSpeedProjection, dite_eq_left hf, P]
  have hvalid {f : Wave} (hf : MemLp f 2 volume) : positiveWave (Q f) := by
    rw [hQ hf]
    exact ⟨Lp.memLp _, openingSelector_positive hc hχ b _⟩
  have hplace {f : Wave} (hf : MemLp f 2 volume) :
      (hvalid hf).1.toLp (Q f) = P (hf.toLp f) := by
    apply Lp.ext
    exact (hvalid hf).1.coeFn_toLp.trans (EventuallyEq.of_eq (hQ hf))
  have hform {f g : Wave} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
      delayedPair χ b f g = ⟪hf.toLp f, A (hg.toLp g)⟫_ℂ := by
    calc
      _ = delayedPair χ b (hf.toLp f) (hg.toLp g) :=
        delayedPair_congr hf.coeFn_toLp.symm hg.coeFn_toLp.symm
      _ = ⟪T (hf.toLp f), T (hg.toLp g)⟫_ℂ :=
        (timeWindow_physical_pair hc hχ b (hf.toLp f) (hg.toLp g)).symm
      _ = _ := (T.adjoint_inner_right (hf.toLp f) (T (hg.toLp g))).symm
  have hnorm {f : Wave} (hf : positiveWave f) :
      (waveGram f f).re = ‖hf.1.toLp f‖ ^ 2 := by
    rw [gram_read hf hf.1]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  refine ⟨?_, ?_⟩
  · intro f hf
    change positiveWave (Q f) ∧ Q (Q f) =ᵐ[volume] Q f ∧ _
    refine ⟨hvalid hf.1, ?_, ?_⟩
    · rw [hQ (hvalid hf.1).1, hplace hf.1, hP₂, ← hQ hf.1]
    · intro g hg
      change waveGram f (Q g) = waveGram (Q f) g ∧
        delayedPair χ b f (Q g) = delayedPair χ b (Q f) g
      have hsym (u v : LineL2) : ⟪u, P v⟫_ℂ = ⟪P u, v⟫_ℂ := by
        have hs : P.adjoint = P := hP.isSelfAdjoint.adjoint_eq
        calc
          _ = ⟪u, P.adjoint v⟫_ℂ := by rw [hs]
          _ = _ := P.adjoint_inner_right _ _
      constructor
      · rw [gram_read hf (hvalid hg.1).1, gram_read (hvalid hf.1) hg.1,
          hplace hf.1, hplace hg.1, hsym]
      · rw [hform hf.1 (hvalid hg.1).1, hform (hvalid hf.1).1 hg.1,
          hplace hf.1, hplace hg.1]
        have hcomm := DFunLike.congr_fun hPA.eq (hg.1.toLp g)
        change P (A (hg.1.toLp g)) = A (P (hg.1.toLp g)) at hcomm
        rw [← hcomm, hsym]
  · intro f hf
    change (waveGram (Q f) (Q f)).re ≤ 2 * (delayedPair χ b (Q f) (Q f)).re ∧ _
    constructor
    · rw [hnorm (hvalid hf.1), hform (hvalid hf.1).1 (hvalid hf.1).1, hplace hf.1]
      have h := sharpWaveCut_right (speedOperator_positive (physicalTaper_measurable hc)
        (physicalTaper_bound hχ) b).isSelfAdjoint (1/2) (hf.1.toLp f)
      change 1/2 * ‖P (hf.1.toLp f)‖ ^ 2 ≤ (⟪P (hf.1.toLp f), A (P (hf.1.toLp f))⟫_ℂ).re at h
      linarith only [h]
    · let g := f - Q f
      change (¬g =ᵐ[volume] 0) → 2 * (delayedPair χ b g g).re < (waveGram g g).re
      intro hn
      have hg : positiveWave g := by
        refine ⟨hf.1.sub (hvalid hf.1).1, ?_⟩
        filter_upwards [hf.2, (hvalid hf.1).2] with k h₁ h₂ hk
        simp only [g, Pi.sub_apply, h₁ hk, h₂ hk, sub_zero]
      have hglp : hg.1.toLp g = hf.1.toLp f - P (hf.1.toLp f) := by
        apply Lp.ext
        filter_upwards [hg.1.coeFn_toLp, hf.1.coeFn_toLp,
          Lp.coeFn_sub (hf.1.toLp f) (P (hf.1.toLp f))] with k h₀ h₁ h₃
        rw [h₀, h₃, Pi.sub_apply, h₁]
        change f k - Q f k = _
        rw [hQ hf.1]
      have hnonzero : hf.1.toLp f - P (hf.1.toLp f) ≠ 0 := by
        intro hz
        apply hn
        rw [← hglp] at hz
        exact hg.1.coeFn_toLp.symm.trans (hz ▸ Lp.coeFn_zero ℂ 2 volume)
      rw [hform hg.1 hg.1, hnorm hg, hglp]
      have h := sharpWaveCut_left (speedOperator_positive (physicalTaper_measurable hc)
        (physicalTaper_bound hχ) b).isSelfAdjoint (1/2) (hf.1.toLp f) hnonzero
      change (⟪hf.1.toLp f - P (hf.1.toLp f), A (hf.1.toLp f - P (hf.1.toLp f))⟫_ℂ).re <
        1 / 2 * ‖hf.1.toLp f - P (hf.1.toLp f)‖ ^ 2 at h
      linarith only [h]

end QG.Scalar.Microscopic
