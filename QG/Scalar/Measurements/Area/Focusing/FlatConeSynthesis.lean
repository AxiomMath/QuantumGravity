import QG.Boson.AmpSpace
import QG.Scalar.Measurements.Area.Focusing.FlatConePairing
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! Hilbert completion of physical mode reconstructions at the same Cauchy mark. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null QG.Boson

private abbrev Ambient := RealFrameAmbient

private def energyGraph (c : Constants) : Submodule ℂ (Ambient × Ambient) where
  carrier := {u | (∀ᵐ k ∂volume, Screen k (frameRep u.1 k)) ∧
    frameRep u.2 =ᵐ[volume] toEnergy c (frameRep u.1)}
  zero_mem' := by
    change (∀ᵐ k ∂volume, Screen k (frameRep (0 : Ambient) k)) ∧
      frameRep 0 =ᵐ[volume] toEnergy c (frameRep 0)
    constructor
    · filter_upwards [realFrame_rep_zero] with k hk
      rw [hk]
      exact screen_zero k
    · filter_upwards [realFrame_rep_zero] with k hk
      simp [hk, toEnergy, weightedAmp]
  add_mem' := by
    rintro u v ⟨hsu, heu⟩ ⟨hsv, hev⟩
    constructor
    · filter_upwards [frameRep_add u.1 v.1, hsu, hsv] with k hk hu hv
      exact hk.symm ▸ screen_add hu hv
    · filter_upwards [frameRep_add u.1 v.1, frameRep_add u.2 v.2, heu, hev]
        with k hk hl hu hv
      dsimp only [Prod.fst_add, Prod.snd_add]
      rw [hl, Pi.add_apply, hu, hv]
      change _ = _ • frameRep (u.1 + v.1) k
      rw [hk, Pi.add_apply, smul_add]
      rfl
  smul_mem' := by
    rintro z u ⟨hs, he⟩
    constructor
    · filter_upwards [frameRep_smul z u.1, hs] with k hk hu
      exact hk.symm ▸ screen_smul z hu
    · filter_upwards [frameRep_smul z u.1, frameRep_smul z u.2, he] with k hk hl hu
      change frameRep (z • u.2) k = toEnergy c (frameRep (z • u.1)) k
      rw [hl, Pi.smul_apply, hu]
      change z • (_ • frameRep u.1 k) = _ • frameRep (z • u.1) k
      rw [hk, Pi.smul_apply, smul_comm]

private theorem energyGraph_closed (c : Constants) :
    IsClosed (energyGraph c : Set (Ambient × Ambient)) := by
  apply IsSeqClosed.isClosed
  intro u v hu huv
  obtain ⟨a, ha, h₁⟩ := (tendstoInMeasure_of_tendsto_Lp huv.fst_nhds).exists_seq_tendsto_ae
  obtain ⟨b, hb, h₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    (huv.snd_nhds.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  have hS : ∀ᵐ k ∂volume, ∀ n, Screen k (frameRep (u (a (b n))).1 k) :=
    ae_all_iff.mpr fun n => (hu (a (b n))).1
  have hE : ∀ᵐ k ∂volume, ∀ n, frameRep (u (a (b n))).2 k =
      toEnergy c (frameRep (u (a (b n))).1) k :=
    ae_all_iff.mpr fun n => (hu (a (b n))).2
  constructor
  · filter_upwards [h₁, hS] with k hk hs
    apply (frame_screen_closed k).mem_of_tendsto
      (b := atTop) (f := fun n => frameRep (u (a (b n))).1 k) _ (Eventually.of_forall hs)
    exact tendsto_pi_nhds.mpr fun i =>
      (PiLp.continuous_apply 2 (fun _ : Component => ℂ) i).continuousAt.tendsto.comp
        (hk.comp hb.tendsto_atTop)
  · filter_upwards [h₁, h₂, hE] with k hk₁ hk₂ he
    funext i
    have hL := (PiLp.continuous_apply 2 (fun _ : Component => ℂ) i).continuousAt.tendsto.comp hk₂
    have hR := ((PiLp.continuous_apply 2 (fun _ : Component => ℂ) i).continuousAt.tendsto.comp
      (hk₁.comp hb.tendsto_atTop)).const_smul (Real.sqrt (c.hbar * ‖k‖))
    have he' : (fun n => frameRep (u (a (b n))).2 k i) =
        (fun n => Real.sqrt (c.hbar * ‖k‖) • frameRep (u (a (b n))).1 k i) :=
      funext fun n => congrFun (he n) i
    exact tendsto_nhds_unique (show Tendsto (fun n => frameRep (u (a (b n))).2 k i) atTop
      (𝓝 (frameRep v.2 k i)) from hL) (he'.symm ▸ hR)

private theorem energyGraph_of_amplitude {c : Constants} {f : Amp}
    (hf : Amplitude f) (he : Amplitude (toEnergy c f)) :
    (ampLp f, ampLp (toEnergy c f)) ∈ energyGraph c := by
  constructor
  · filter_upwards [frameRep_ampLp hf, hf.2] with k hk hsk
    exact hk.symm ▸ hsk
  · filter_upwards [frameRep_ampLp hf, frameRep_ampLp he] with k hk hke
    simpa only [toEnergy, weightedAmp, hk] using hke

private theorem frameRep_pair (u v : Ambient) :
    pairAmp (frameRep u) (frameRep v) = ⟪u, v⟫_ℂ := by
  simp only [pairAmp, L2.inner_def, PiLp.inner_apply, RCLike.inner_apply', frameRep]

private theorem frameRep_memLp (v : Ambient) (a : Component) :
    MemLp (fun k => frameRep v k a) 2 volume :=
  (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp v

private theorem energyGraph_amplitude {c : Constants} {u : Ambient × Ambient}
    (hu : u ∈ energyGraph c) :
    Amplitude (frameRep u.1) ∧ Amplitude (toEnergy c (frameRep u.1)) := by
  have h := hu.1
  refine ⟨⟨frameRep_memLp _, h⟩, ⟨fun i => MemLp.ae_eq ?_ (frameRep_memLp u.2 i), ?_⟩⟩
  · exact hu.2.mono fun k hk => congrFun hk i
  · filter_upwards [h] with k hk
    exact screen_smul (Real.sqrt (c.hbar * ‖k‖) : ℂ) hk

private theorem summable_orthogonal {a : ModeIndex → Ambient}
    (ho : ∀ i j, i ≠ j → ⟪a i, a j⟫_ℂ = 0) (hs : Summable fun j => ‖a j‖^2) :
    Summable a := by
  let V (j : ModeIndex) := ℂ ∙ a j
  let v (j : ModeIndex) : V j := ⟨a j, Submodule.mem_span_singleton_self _⟩
  have h : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) := by
    intro i j hij u w
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp u.property
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp w.property
    change ⟪(u : Ambient), (w : Ambient)⟫_ℂ = 0
    rw [← hr, ← hs, inner_smul_left, inner_smul_right, ho i j hij, mul_zero, mul_zero]
  exact (h.summable_iff_norm_sq_summable v).2 hs

def modeFourierPair (F G : Profile) (j : ModeIndex) : ℂ :=
  ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * conj (transform1 (F j) ξ) * transform1 (G j) ξ

/-- Modewise linear inverse data at the chosen physical mark, with the full
complex Gram and weighted-energy bounds on every smooth trace. -/
structure MarkedModeInverse (c : Constants) (I : Band) where
  mode : ModeIndex → (ℝ → ℝ) → Amp
  valid : ∀ {Y}, smoothList Y I.range → ∀ j,
    Amplitude (mode j (transformShape Y j)) ∧
      Amplitude (toEnergy c (mode j (transformShape Y j)))
  gram : ∀ {F G}, smoothList F I.range → smoothList G I.range → ∀ i j,
    pairAmp (mode i (transformShape F i)) (mode j (transformShape G j)) =
      if i = j then 2 * modeFourierPair (transformShape F) (transformShape G) i / c.hbar else 0
  energyOrthogonal : ∀ {Y}, smoothList Y I.range → ∀ i j, i ≠ j →
    pairAmp (toEnergy c (mode i (transformShape Y i)))
      (toEnergy c (mode j (transformShape Y j))) = 0
  energyEstimate : ∀ {Y}, smoothList Y I.range → ∀ j,
    normAmp (toEnergy c (mode j (transformShape Y j))) ^ 2 ≤ flatCone_modeEnergy (transformShape Y) j
  realLinear : ∀ {F G}, smoothList F I.range → smoothList G I.range → ∀ (a : ℝ) j,
    mode j (transformShape (a • F + G) j) =ᵐ[volume]
      a • mode j (transformShape F j) + mode j (transformShape G j)

namespace MarkedModeInverse

variable {c : Constants} {I : Band} (B : MarkedModeInverse c I)

private def amplitudeMode (F : Profile) (j : ModeIndex) := ampLp (B.mode j (F j))

private def energyMode (F : Profile) (j : ModeIndex) := ampLp (toEnergy c (B.mode j (F j)))

/-- The physical amplitude synthesized by completing the marked mode sections in L². -/
def inverse (F : Profile) : Amp := frameRep (∑' j, B.amplitudeMode F j)

private theorem amplitudeSummable {Y : Profile} (hY : smoothList Y I.range) :
    Summable (B.amplitudeMode (transformShape Y)) := by
  have hs : Summable (modeFourierPair (transformShape Y) (transformShape Y)) :=
    flatCone_modeGram_summable hY hY
  apply summable_orthogonal
  · intro i j hij
    simp only [amplitudeMode, ampLp_inner (B.valid hY i).1 (B.valid hY j).1,
      B.gram hY hY i j, ite_eq_right hij]
  · refine ((Complex.reCLM.summable (((hs.mul_left (2 : ℂ)).div_const (c.hbar : ℂ)))).congr ?_)
    intro j
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), amplitudeMode,
      ampLp_inner (B.valid hY j).1 (B.valid hY j).1, B.gram hY hY j j, ite_eq_left rfl]
    rfl

private theorem energySummableLp {Y : Profile} (hY : smoothList Y I.range) :
    Summable (B.energyMode (transformShape Y)) := by
  apply summable_orthogonal
  · intro i j hij
    simpa only [energyMode, ampLp_inner (B.valid hY i).2 (B.valid hY j).2] using
      B.energyOrthogonal hY i j hij
  · apply Summable.of_nonneg_of_le (fun j => sq_nonneg _) _ (flatCone_modeEnergy_summable hY)
    intro j
    rw [energyMode, ampLp_norm (B.valid hY j).2]
    exact B.energyEstimate hY j

/-- The same angular partial sums converge in the physical amplitude and its
weighted energy, so the completed inverse has finite energy in the canonical sense. -/
theorem finite {Y : Profile} (hY : smoothList Y I.range) :
    Amplitude (B.inverse (transformShape Y)) ∧
      Amplitude (toEnergy c (B.inverse (transformShape Y))) := by
  have hSum := (B.amplitudeSummable hY).hasSum.prodMk (B.energySummableLp hY).hasSum
  have hMember (j : ModeIndex) :
      (B.amplitudeMode (transformShape Y) j, B.energyMode (transformShape Y) j) ∈ energyGraph c :=
    energyGraph_of_amplitude (B.valid hY j).1 (B.valid hY j).2
  have hLimit : ((∑' j, B.amplitudeMode (transformShape Y) j),
      (∑' j, B.energyMode (transformShape Y) j)) ∈ energyGraph c :=
    (energyGraph_closed c).mem_of_tendsto hSum
      (Eventually.of_forall fun s => Submodule.sum_mem (energyGraph c) fun j _ => hMember j)
  exact energyGraph_amplitude hLimit

/-- The full complex Gram of the completed marked inverse is the given
whole-cone Fourier Gram, including the off-diagonal mode cancellations. -/
theorem pair {F G : Profile} (hF : smoothList F I.range) (hG : smoothList G I.range) :
    pairAmp (B.inverse (transformShape F)) (B.inverse (transformShape G)) =
      shearGram (transformShape F) (transformShape G) / c.hbar := by
  let F' := transformShape F
  let G' := transformShape G
  let q (j : ModeIndex) := 2 * modeFourierPair F' G' j / c.hbar
  have hF' := (B.amplitudeSummable hF).hasSum
  have hG' := (B.amplitudeSummable hG).hasSum
  have hL : HasSum q ⟪∑' j, B.amplitudeMode F' j, ∑' j, B.amplitudeMode G' j⟫_ℂ := by
    have ht := hF'.inner (𝕜 := ℂ) hG'
    apply ht.congr'
    exact Eventually.of_forall fun s => by
      change ⟪∑ i ∈ s, B.amplitudeMode F' i, ∑ j ∈ s, B.amplitudeMode G' j⟫_ℂ = ∑ i ∈ s, q i
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
      · simp only [amplitudeMode, ampLp_inner (B.valid hF i).1 (B.valid hG i).1,
          B.gram hF hG i i, ite_true, q, F', G']
      · intro j _ hij
        change ⟪ampLp (B.mode i (transformShape F i)),
          ampLp (B.mode j (transformShape G j))⟫_ℂ = 0
        rw [ampLp_inner (B.valid hF i).1 (B.valid hG j).1, B.gram hF hG i j, ite_eq_right hij.symm]
  change pairAmp (frameRep (∑' j, B.amplitudeMode F' j))
    (frameRep (∑' j, B.amplitudeMode G' j)) = _
  rw [frameRep_pair, ← hL.tsum_eq, tsum_div_const, tsum_mul_left]
  rfl

/-- Real linearity of the common marked inverse after passing to its L² representative. -/
theorem inverse_realLinear {F G : Profile} (hF : smoothList F I.range)
    (hG : smoothList G I.range) (a : ℝ) :
    B.inverse (transformShape (a • F + G)) =ᵐ[volume]
      a • B.inverse (transformShape F) + B.inverse (transformShape G) := by
  have cast_smul (f : Amp) : (a : ℂ) • f = a • f := by
    funext k i
    exact (show a • f k i = (a : ℂ) * f k i from Complex.real_smul).symm
  have h (j : ModeIndex) :
      B.amplitudeMode (transformShape (a • F + G)) j =
        (a : ℂ) • B.amplitudeMode (transformShape F) j +
          B.amplitudeMode (transformShape G) j := by
    have hEq := (B.realLinear hF hG a j).trans
      (Eventually.of_forall fun k => congrFun
        (congrArg (· + B.mode j (transformShape G j)) (cast_smul _).symm) k)
    have hFj := (B.valid hF j).1
    have hGj := (B.valid hG j).1
    have hr := amplitude_add (amplitude_smul (a : ℂ) hFj) hGj
    have hl : Amplitude (B.mode j (transformShape (a • F + G) j)) := by
      refine ⟨fun i => MemLp.ae_eq ((hEq.fun_comp fun x => x i).symm) (hr.1 i), ?_⟩
      filter_upwards [hEq, hr.2] with k hk hscreen
      exact hk.symm ▸ hscreen
    dsimp only [amplitudeMode]
    rw [ampLp_congr hl hr hEq, ampLp_add (amplitude_smul (a : ℂ) hFj) hGj,
      ampLp_smul _ hFj]
  have hSum (Y : Profile) (hY : smoothList Y I.range) := B.amplitudeSummable hY
  unfold inverse
  simp_rw [h]
  rw [((hSum F hF).const_smul (a : ℂ)).tsum_add (hSum G hG),
    (hSum F hF).tsum_const_smul (a : ℂ)]
  exact (frameRep_add _ _).trans (((frameRep_smul (a : ℂ) _).trans
    (Eventually.of_forall (congrFun (cast_smul _)))).add Filter.EventuallyEq.rfl)

/-- All mode tests for an independent annular input use its same marked
geodesic family over the full positive ray. -/
def ModeDuality (H : Harmonics) : Prop :=
  ∀ z, Annular z → ∃ U, Canonical.FlatCone.RaysAt c I z U ∧
    ∀ Y, smoothList Y I.range → ∀ j,
      let g := transformShape Y j
      let integrand := fun t => deriv (Canonical.FlatCone.profile c H z U j) t * g t
      IntegrableOn integrand (Ioi 0) ∧
        (∫ t in Ioi (0 : ℝ), integrand t) = c.hbar * (pairAmp z (B.mode j g)).im

/-- Full-ray duality of the completed inverse from the physical flux of each
marked mode against the same annular input. -/
theorem duality {H : Harmonics} (hMode : B.ModeDuality H) :
    Canonical.FlatCone.Duality c H I B.inverse := by
  intro z hz
  obtain ⟨U, hU, hFlux⟩ := hMode z hz
  refine ⟨U, hU, fun Y hY => ⟨fun j => (hFlux Y hY j).1, ?_⟩⟩
  have hSum := (B.amplitudeSummable hY).hasSum
  have hPair u : ⟪ampLp z, u⟫_ℂ = pairAmp z (frameRep u) := by
    rw [← frameRep_pair, realFrame_pair_congr (frameRep_ampLp hz.1) Filter.EventuallyEq.rfl]
  have h := (Complex.imCLM.hasSum ((innerSL ℂ (ampLp z)).hasSum hSum)).mul_left c.hbar
  change HasSum (fun j => c.hbar * (⟪ampLp z, B.amplitudeMode (transformShape Y) j⟫_ℂ).im)
    (c.hbar * (⟪ampLp z, ∑' j, B.amplitudeMode (transformShape Y) j⟫_ℂ).im) at h
  rw [hPair] at h
  refine h.congr_fun fun j => ?_
  rw [amplitudeMode, ampLp_inner hz.1 (B.valid hY j).1]
  exact (hFlux Y hY j).2

/-- The admissibility condition for the weak geometric construction is the
actual smooth-energy condition on the completed marked inverse. -/
def toFlatInverse {x : Realized c} {e : Canonical.Background x} {H : Harmonics}
    (bundle : Profile → ℝ → Rays)
    (hDuality : B.ModeDuality H)
    (hWeak : ∀ Y, smoothList Y I.range →
      SmoothEnergy (toEnergy c (B.inverse (transformShape Y))) →
      Canonical.Null.WeakBundle e H I Y (B.inverse (transformShape Y)) (bundle Y)) :
    Canonical.Null.FlatInverse e H I where
  inverse := B.inverse
  bundle := bundle
  realLinear _ _ hF hG a := B.inverse_realLinear hF hG a
  norm _ _ hF hG := B.pair hF hG
  duality := B.duality hDuality
  finite _ hY := B.finite hY
  traces Y hY hSmooth := hWeak Y hY hSmooth

end MarkedModeInverse


end QG.Scalar.Laboratory
