import QG.Scalar.Measurements.Area.Traces.ModeRadial
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenCoordinates
import QG.Scalar.Measurements.Area.Focusing.FlatConeSynthesis

/-! Marked inverse in the physical screened Hilbert space. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Classical ContDiff ComplexConjugate Interval InnerProductSpace Topology

namespace QG.Scalar.Measurements.Area.Cone
open ScalarModel ScalarModel.BH ScalarModel.Null QG.Boson QG.Scalar.Laboratory QG.Scalar.Records
open QG.Scalar.Evaporation.TerminalAngularTranslation QG.Scalar.Barriers

open private dialScreen_valid dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private tipChart_factor tipFactor tipFactor_ne_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private tip_polar_radius tip_norm_sq_integral from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private polarPoint polarPoint_measurableEmbedding polarPoint_measurePreserving
  polar_weighted_measure radialDensity from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition
open private transform1_of_integrable_continuous from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private transform1_integrable_eq wave_integrable wave from QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram

local instance : SigmaFinite areaRadialMeasure :=
  SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance)

private def radialScale (c : Constants) (p : ℝ) : ℝ := 4*p/Real.sqrt (2*c.hbar*p)

private def radialWave (c : Constants) (u : ℝ → ℝ) (p : ℝ) : ℂ :=
  (radialScale c p : ℂ) * transform1 u (2*p)

private def radialEnergyWeight (c : Constants) (p : ℝ) : ℝ := Real.sqrt (c.hbar*p)

/-- The physical tip coordinate for a marked mode. The time phase and the
factor `i` in Cartesian coordinates cancel in the tip chart. -/
def modeCoefficient (c : Constants) (j : ModeIndex) (f : ℝ → ℝ) (p : Ioi (0 : ℝ)) : ℂ :=
  radialWave c (lowerAll j.degree f) p.val

private theorem radialScale_sq (c : Constants) {p : ℝ} (hp : 0 < p) :
    radialScale c p ^ 2 = (4/c.hbar)*(2*p) := by
  unfold radialScale
  rw [div_pow, Real.sq_sqrt (by positivity [c.quantum])]
  field_simp [c.quantum.ne', hp.ne']
  ring

private theorem radialWave_normSq (c : Constants) (u : ℝ → ℝ) {p : ℝ} (hp : 0 < p) :
    ‖radialWave c u p‖^2 = (4/c.hbar)*((2*p)*‖transform1 u (2*p)‖^2) := by
  rw [radialWave, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
    radialScale_sq c hp]
  ring

private theorem energyWave_normSq (c : Constants) (u : ℝ → ℝ) {p : ℝ} (hp : 0 < p) :
    ‖(radialEnergyWeight c p : ℂ) * radialWave c u p‖^2 =
      2*((2*p)^2*‖transform1 u (2*p)‖^2) := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, radialEnergyWeight,
    Real.sq_sqrt (by positivity [c.quantum]), radialWave_normSq c u hp]
  field_simp [c.quantum.ne']
  norm_num

private theorem radialWave_measurable (c : Constants) {u : ℝ → ℝ} (hu : Integrable u) :
    Measurable (radialWave c u) := by
  have hF := (transform1_of_integrable_continuous hu).measurable
  unfold radialWave radialScale
  fun_prop

private theorem radialWave_memLp (c : Constants) {u : ℝ → ℝ} (hu : GramData u) :
    MemLp (fun p : Ioi (0 : ℝ) => radialWave c u p.val) 2 areaRadialMeasure := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun ξ : ℝ => ξ*‖transform1 u ξ‖^2) 0
    (by norm_num : 0 < (2:ℝ))).2 (by simpa only [mul_zero] using hu.weightedIntegrable)
  apply (memLp_two_iff_integrable_sq_norm
    ((radialWave_measurable c hu.integrable).comp measurable_subtype_coe).aestronglyMeasurable).2
  have hi := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 (h.const_mul (4/c.hbar))
  exact hi.congr (ae_of_all _ fun p => (radialWave_normSq c u p.property).symm)

private theorem energyWave_memLp (c : Constants) {u : ℝ → ℝ} (hu : Integrable u)
    (he : IntegrableOn (fun ξ : ℝ => ξ^2*‖transform1 u ξ‖^2) (Ioi 0)) :
    MemLp (fun p : Ioi (0 : ℝ) => (radialEnergyWeight c p.val : ℂ) * radialWave c u p.val)
      2 areaRadialMeasure := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun ξ : ℝ => ξ^2*‖transform1 u ξ‖^2) 0
    (by norm_num : 0 < (2:ℝ))).2 (by simpa only [mul_zero] using he)
  have hm : Measurable (fun p => (radialEnergyWeight c p : ℂ) * radialWave c u p) := by
    have hR := radialWave_measurable c hu
    unfold radialEnergyWeight
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm (hm.comp measurable_subtype_coe).aestronglyMeasurable).2
  have hi := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 (h.const_mul 2)
  exact hi.congr (ae_of_all _ fun p => (energyWave_normSq c u p.property).symm)

private def coefficientLp (c : Constants) (j : ModeIndex) (f : ℝ → ℝ) : AreaRadialLp :=
  if h : MemLp (modeCoefficient c j f) 2 areaRadialMeasure then h.toLp _ else 0

private theorem coefficientLp_ae (c : Constants) (j : ModeIndex) {f : ℝ → ℝ}
    (h : MemLp (modeCoefficient c j f) 2 areaRadialMeasure) :
    (coefficientLp c j f : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] modeCoefficient c j f := by
  rw [coefficientLp, dite_eq_left h]
  exact h.coeFn_toLp

private def synth (t : ℝ) (j : ModeIndex) (u : AreaRadialLp) : dialScreen :=
  (areaEnclosureScreenCoordinates t).symm (lp.single 2 j u)

/-- The reconstructed single mode in the screened Cartesian Hilbert space. -/
def modeScreen (c : Constants) (I : Band) (j : ModeIndex) (f : ℝ → ℝ) : dialScreen :=
  synth (2*I.center) j (coefficientLp c j f)

private def rep (v : dialScreen) : Amp := frameRep (v : RealFrameAmbient)

/-- The marked Cartesian amplitude for a single transformed real profile. -/
def modeAmp (c : Constants) (I : Band) (j : ModeIndex) (f : ℝ → ℝ) : Amp :=
  rep (modeScreen c I j f)

theorem modeScreen_coordinate {Y : Profile} {I : Band} (hY : smoothList Y I.range)
    (c : Constants) (j : ModeIndex) :
    ((areaEnclosureScreenCoordinates (2*I.center)
      (modeScreen c I j (transformShape Y j)) j : AreaRadialLp) : Ioi (0 : ℝ) → ℂ)
      =ᵐ[areaRadialMeasure] modeCoefficient c j (transformShape Y j) := by
  simp only [modeScreen, synth, LinearIsometryEquiv.apply_symm_apply, lp.single_apply_self]
  exact coefficientLp_ae c j (radialWave_memLp c (transformed_lowerAll_data hY j).1)

private theorem synth_chart_ae (t : ℝ) (j : ModeIndex) (u : AreaRadialLp) :
    areaEnclosureTipChart t (rep (synth t j u)) =ᵐ[radialAngularMeasure]
      fun q => u q.2 • solidModeVector modes j q.1 := by
  have h := areaEnclosureScreenPolar_ae t (synth t j u)
  have hID : areaEnclosureScreenPolar t (synth t j u) =
      areaTipCoordinates.symm (lp.single 2 j u) := by
    apply areaTipCoordinates.injective
    change areaEnclosureScreenCoordinates t (synth t j u) = _
    simp [synth]
  rw [hID] at h
  exact h.symm.trans (areaTipCoordinates_symm_single_ae j u)

private theorem ae_cart_of_ae_polar {P : Space3 → Prop}
    (h : ∀ᵐ q ∂radialAngularMeasure, P (polarPoint q)) : ∀ᵐ k ∂volume, P k := by
  rw [← polarPoint_measurePreserving.map_eq, polarPoint_measurableEmbedding.ae_map_iff, polar_weighted_measure]
  exact (withDensity_absolutelyContinuous radialAngularMeasure radialDensity).ae_le h

private theorem synth_energy_ae (c : Constants) (t : ℝ) (j : ModeIndex) (u v : AreaRadialLp)
    (hv : (v : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      fun p => (radialEnergyWeight c p.val : ℂ) * u p) :
    rep (synth t j v) =ᵐ[volume] toEnergy c (rep (synth t j u)) := by
  apply ae_cart_of_ae_polar
  have h := (Measure.quasiMeasurePreserving_snd (μ := solid) (ν := areaRadialMeasure)).ae hv
  filter_upwards [synth_chart_ae t j u, synth_chart_ae t j v, h] with q hu hV hq
  change v q.2 = _ at hq
  rw [tipChart_factor] at hu hV
  have hweighted : tipFactor t q • packFrame (rep (synth t j v)) (polarPoint q) =
      (radialEnergyWeight c q.2.val : ℂ) •
        (tipFactor t q • packFrame (rep (synth t j u)) (polarPoint q)) := by
    rw [hu, hV, hq, mul_smul]
  rw [smul_comm (radialEnergyWeight c q.2.val : ℂ) (tipFactor t q)] at hweighted
  have hp := smul_right_injective RealFrameFibre (tipFactor_ne_zero t q) hweighted
  funext i
  have he := congrArg (fun w : RealFrameFibre => w i) hp
  rw [toEnergy, weightedAmp]
  change rep (synth t j v) (polarPoint q) i = _
  simpa [packFrame, radialEnergyWeight, tip_polar_radius, Complex.real_smul] using he

private theorem rep_pair (u v : dialScreen) : pairAmp (rep u) (rep v) = ⟪u,v⟫_ℂ := by
  rw [rep, rep, ← ampLp_inner (dialScreen_valid u) (dialScreen_valid v),
    dialScreen_rep, dialScreen_rep]
  rfl

private theorem synth_pair (t : ℝ) (i j : ModeIndex) (u v : AreaRadialLp) :
    pairAmp (rep (synth t i u)) (rep (synth t j v)) =
      if i = j then ⟪u,v⟫_ℂ else 0 := by
  rw [rep_pair, synth, synth, (areaEnclosureScreenCoordinates t).symm.inner_map_map,
    lp.inner_single_left]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

private theorem radialWave_pair (c : Constants) {u v : ℝ → ℝ} {p : ℝ} (hp : 0 < p) :
    conj (radialWave c u p) * radialWave c v p =
      ((4/c.hbar : ℝ) : ℂ) * ((2*p : ℝ) : ℂ) *
        (conj (transform1 u (2*p)) * transform1 v (2*p)) := by
  simp only [radialWave, map_mul, Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← pow_two, radialScale_sq c hp, Complex.ofReal_mul]

private theorem radialWave_inner (c : Constants) {u v : ℝ → ℝ} (hu : GramData u) (hv : GramData v) :
    ⟪(radialWave_memLp c hu).toLp _, (radialWave_memLp c hv).toLp _⟫_ℂ =
      2 * radialGram u v / c.hbar := by
  let T (ξ : ℝ) : ℂ := (ξ : ℂ) * (conj (transform1 u ξ) * transform1 v ξ)
  rw [L2.inner_def]
  calc
    _ = ∫ p : Ioi (0 : ℝ), ((4/c.hbar : ℝ) : ℂ) * T (2*p.val) ∂areaRadialMeasure := by
      apply integral_congr_ae
      filter_upwards [(radialWave_memLp c hu).coeFn_toLp, (radialWave_memLp c hv).coeFn_toLp] with p hu' hv'
      simp only [RCLike.inner_apply, hu', hv']
      rw [mul_comm, radialWave_pair c p.property]
      unfold T
      ring
    _ = _ := by
      rw [integral_subtype_comap measurableSet_Ioi (fun p => ((4/c.hbar : ℝ) : ℂ) * T (2*p)),
        integral_const_mul, integral_comp_mul_left_Ioi T 0 (by norm_num : 0 < (2 : ℝ))]
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_ofNat, mul_zero]
      change 4 / (c.hbar : ℂ) * (2⁻¹ * radialGram u v) = _
      ring

private theorem modeAmp_mem (c : Constants) (I : Band) (j : ModeIndex) (f : ℝ → ℝ) :
    Amplitude (modeAmp c I j f) :=
  dialScreen_valid _

private theorem modeAmp_energy (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (j : ModeIndex) :
    let u := lowerAll j.degree (transformShape Y j)
    ∃ v : AreaRadialLp,
      ((v : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
        fun p => (radialEnergyWeight c p.val : ℂ) * radialWave c u p.val) ∧
      rep (synth (2*I.center) j v) =ᵐ[volume]
        toEnergy c (modeAmp c I j (transformShape Y j)) := by
  intro u
  have hg := (transformed_lowerAll_data hY j).1
  have hE := energyWave_memLp c hg.integrable (transformed_lowerAll_frequency_energy hY j).1.integrableOn
  let v := hE.toLp _
  refine ⟨v, hE.coeFn_toLp, ?_⟩
  apply synth_energy_ae
  filter_upwards [hE.coeFn_toLp, coefficientLp_ae c j (radialWave_memLp c hg)] with p hv hu
  change v p = _
  rw [hv, hu]
  rfl

private theorem synth_energy_integral (c : Constants) (t : ℝ) (j : ModeIndex) {u : ℝ → ℝ}
    {v : AreaRadialLp}
    (hv : (v : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      fun p => (radialEnergyWeight c p.val : ℂ) * radialWave c u p.val) :
    normAmp (rep (synth t j v))^2 = ∫ ξ in Ioi (0 : ℝ), ξ^2*‖transform1 u ξ‖^2 := by
  have hn : (⟪v, v⟫_ℂ).re = ‖v‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [normAmp, synth_pair, ite_eq_left rfl, hn, Real.sq_sqrt (sq_nonneg _), tip_norm_sq_integral]
  calc
    _ = ∫ p : Ioi (0 : ℝ), 2*((2*p.val)^2 * ‖transform1 u (2*p.val)‖^2) ∂areaRadialMeasure := by
      apply integral_congr_ae
      filter_upwards [hv] with p hp
      rw [hp, energyWave_normSq c u p.property]
    _ = _ := by
      let W (ξ : ℝ) := ξ^2*‖transform1 u ξ‖^2
      change (∫ p : Ioi (0 : ℝ), 2*W (2*p.val) ∂areaRadialMeasure) = _
      rw [integral_subtype_comap measurableSet_Ioi (fun p => 2*W (2*p)), integral_const_mul,
        integral_comp_mul_left_Ioi W 0 (by norm_num : 0 < (2 : ℝ)), mul_zero, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]

private theorem fourier_realLinear (a : ℝ) {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (ξ : ℝ) : transform1 (a • f + g) ξ = (a : ℂ)*transform1 f ξ + transform1 g ξ := by
  have hi : Integrable (a • f + g) := (hf.const_mul a).add hg
  rw [transform1_integrable_eq hi, transform1_integrable_eq hf, transform1_integrable_eq hg]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    mul_add]
  have he (r : ℝ) : wave ξ r * ((a : ℂ) * (f r : ℂ)) =
      (a : ℂ)*(wave ξ r * (f r : ℂ)) := by ring
  simp_rw [he]
  rw [integral_add ((wave_integrable hf ξ).const_mul _) (wave_integrable hg ξ), integral_const_mul]
  ring

private theorem modeAmp_realLinear (c : Constants) {I : Band} {Y Z : Profile}
    (hY : smoothList Y I.range) (hZ : smoothList Z I.range) (a : ℝ) (j : ModeIndex) :
    modeAmp c I j (transformShape (a • Y + Z) j) =ᵐ[volume]
      a • modeAmp c I j (transformShape Y j) + modeAmp c I j (transformShape Z j) := by
  have hYd := (transformed_lowerAll_data hY j).1
  have hZd := (transformed_lowerAll_data hZ j).1
  have hA := radialWave_memLp c hYd
  have hB := radialWave_memLp c hZd
  have hR : modeCoefficient c j (transformShape (a • Y + Z) j) =
      (a : ℂ) • modeCoefficient c j (transformShape Y j) + modeCoefficient c j (transformShape Z j) := by
    funext p
    rw [modeCoefficient, transformed_lowerAll_realLinear hY hZ a j]
    simp only [modeCoefficient, radialWave, fourier_realLinear a hYd.integrable hZd.integrable,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hC : MemLp (modeCoefficient c j (transformShape (a • Y + Z) j)) 2 areaRadialMeasure :=
    hR.symm ▸ (hA.const_smul (a : ℂ)).add hB
  have hLp :
      coefficientLp c j (transformShape (a • Y + Z) j) =
        (a : ℂ) • coefficientLp c j (transformShape Y j) + coefficientLp c j (transformShape Z j) := by
    apply Lp.ext
    filter_upwards [coefficientLp_ae c j hC, coefficientLp_ae c j hA, coefficientLp_ae c j hB,
      Lp.coeFn_smul (a : ℂ) (coefficientLp c j (transformShape Y j)),
      Lp.coeFn_add ((a : ℂ) • coefficientLp c j (transformShape Y j))
        (coefficientLp c j (transformShape Z j))] with p hc ha hb hs hsum
    rw [hc, hR, hsum]
    simp only [Pi.add_apply, Pi.smul_apply, hs, ha, hb]
  unfold modeAmp modeScreen synth rep
  rw [hLp, lp.single_add, lp.single_smul, map_add, map_smul]
  filter_upwards [frameRep_add ((a : ℂ) • ((areaEnclosureScreenCoordinates (2*I.center)).symm
      (lp.single 2 j (coefficientLp c j (transformShape Y j))) : RealFrameAmbient))
      ((areaEnclosureScreenCoordinates (2*I.center)).symm
        (lp.single 2 j (coefficientLp c j (transformShape Z j))) : RealFrameAmbient),
    frameRep_smul (a : ℂ) ((areaEnclosureScreenCoordinates (2*I.center)).symm
      (lp.single 2 j (coefficientLp c j (transformShape Y j))) : RealFrameAmbient)] with k h₁ h₂
  simp only [Submodule.coe_add, Submodule.coe_smul, h₁]
  simp only [Pi.add_apply, h₂, Pi.smul_apply]
  congr 1

/-- The physical norm equals the characteristic energy of the complete transform. -/
theorem modeAmp_energy_eq (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (j : ModeIndex) :
    normAmp (toEnergy c (modeAmp c I j (transformShape Y j))) ^ 2 =
      flatCone_modeEnergy (transformShape Y) j := by
  obtain ⟨v, hv, hE⟩ := modeAmp_energy c hY j
  rw [← norm_congr hE, synth_energy_integral c _ _ hv,
    (transformed_lowerAll_frequency_energy hY j).2]

/-- The marked all-degree inverse on the actual scalar and two tensor
screen families. The energy estimate is an equality on these data. -/
def markedModeInverse (c : Constants) (I : Band) : MarkedModeInverse c I where
  mode := modeAmp c I
  valid := by
    intro Y hY j
    obtain ⟨v, _, hv⟩ := modeAmp_energy c hY j
    exact ⟨modeAmp_mem c I j _, amplitude_congr hv (dialScreen_valid _)⟩
  gram := by
    intro Y Z hY hZ i j
    unfold modeAmp modeScreen
    rw [synth_pair]
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      have hYd := (transformed_lowerAll_data hY i).1
      have hZd := (transformed_lowerAll_data hZ i).1
      have hAy : MemLp (modeCoefficient c i (transformShape Y i)) 2 areaRadialMeasure :=
        radialWave_memLp c hYd
      have hAz : MemLp (modeCoefficient c i (transformShape Z i)) 2 areaRadialMeasure :=
        radialWave_memLp c hZd
      unfold coefficientLp
      rw [dite_eq_left hAy, dite_eq_left hAz]
      calc
        _ = 2 * radialGram (lowerAll i.degree (transformShape Y i))
            (lowerAll i.degree (transformShape Z i)) / c.hbar := radialWave_inner c hYd hZd
        _ = _ := by
          rw [transformed_lowerAll_gram hY hZ]
          unfold modeFourierPair radialGram
          simp_rw [mul_assoc]
    · simp [hij]
  energyOrthogonal := by
    intro Y hY i j hij
    obtain ⟨u, _, hu⟩ := modeAmp_energy c hY i
    obtain ⟨v, _, hv⟩ := modeAmp_energy c hY j
    rw [← realFrame_pair_congr hu hv, synth_pair, ite_eq_right hij]
  energyEstimate hY j := (modeAmp_energy_eq c hY j).le
  realLinear := fun hY hZ a j => modeAmp_realLinear c hY hZ a j

end QG.Scalar.Measurements.Area.Cone
