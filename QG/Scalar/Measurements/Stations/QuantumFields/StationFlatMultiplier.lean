import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatMode

/-! Radial multipliers preserve the marked flat modal decomposition. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Evaporation.TerminalAngularTranslation

open private radialWave radialWave_normSq radialWave_measurable radialWave_memLp
  coefficientLp coefficientLp_ae synth rep synth_chart_ae ae_cart_of_ae_polar synth_pair
  from QG.Scalar.Measurements.Area.Traces.Modes
open private tipChart_factor tipFactor tipFactor_ne_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private tip_polar_radius tip_norm_sq_integral from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private dialScreen_valid from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition
open private polarPoint from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation

set_option autoImplicit false

private theorem stationFlatMultiplier_synth_ae (t : ℝ) (j : ModeIndex)
    (W : ℝ → ℝ) (u v : AreaRadialLp)
    (hv : (v : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun p => (W p.val : ℂ) * u p) :
    rep (synth t j v) =ᵐ[volume] weightAmp (fun k => W ‖k‖) (rep (synth t j u)) := by
  apply ae_cart_of_ae_polar
  let : SigmaFinite areaRadialMeasure :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [map_comap_subtype_coe measurableSet_Ioi]
      infer_instance)
  have h := (Measure.quasiMeasurePreserving_snd (μ := solid) (ν := areaRadialMeasure)).ae hv
  filter_upwards [synth_chart_ae t j u, synth_chart_ae t j v, h] with q hu hV hq
  change v q.2 = _ at hq
  rw [tipChart_factor] at hu hV
  have hWeighted : tipFactor t q • packFrame (rep (synth t j v)) (polarPoint q) =
      (W q.2.val : ℂ) • (tipFactor t q • packFrame (rep (synth t j u)) (polarPoint q)) := by
    rw [hu, hV, hq, mul_smul]
  rw [smul_comm (W q.2.val : ℂ) (tipFactor t q)] at hWeighted
  have hPack := smul_right_injective RealFrameFibre (tipFactor_ne_zero t q) hWeighted
  funext i
  have he := congrArg (fun w : RealFrameFibre => w i) hPack
  rw [weightAmp]
  simpa [packFrame, tip_polar_radius] using he

private theorem stationFlatMultiplier_wave_norm_sq
    (c : Constants) (W u : ℝ → ℝ) {p : ℝ} (hp : 0 < p) :
    ‖(W p : ℂ) * radialWave c u p‖^2 =
      (W p)^2 * (8*p/c.hbar) * ‖transform1 u (2*p)‖^2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, radialWave_normSq c u hp]
  ring

private theorem stationFlatMultiplier_rep
    (c : Constants) (I : Band) (j : ModeIndex) (W : ℝ → ℝ) (hW : Measurable W)
    {f : ℝ → ℝ} (hf : GramData f)
    (hInt : IntegrableOn (fun p : ℝ => (W p)^2 * (8*p/c.hbar) *
      ‖transform1 (lowerAll j.degree f) (2*p)‖^2) (Ioi 0)) :
    ∃ v : AreaRadialLp,
      ((v : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
        fun p => (W p.val : ℂ) * radialWave c (lowerAll j.degree f) p.val) ∧
      rep (synth (2*I.center) j v) =ᵐ[volume] weightAmp (fun k => W ‖k‖) (modeAmp c I j f) := by
  let u := lowerAll j.degree f
  have hg : GramData u := hf.lowerAll _
  have hMeas : Measurable (fun p : ℝ => (W p : ℂ) * radialWave c u p) :=
    (Complex.measurable_ofReal.comp hW).mul (radialWave_measurable c hg.integrable)
  have hMem : MemLp (fun p : Ioi (0 : ℝ) => (W p.val : ℂ) * radialWave c u p.val)
      2 areaRadialMeasure := by
    apply (memLp_two_iff_integrable_sq_norm
      (hMeas.comp measurable_subtype_coe).aestronglyMeasurable).2
    have hi := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hInt
    exact hi.congr (ae_of_all _ fun p => (stationFlatMultiplier_wave_norm_sq c W u p.property).symm)
  refine ⟨hMem.toLp _, hMem.coeFn_toLp, ?_⟩
  unfold modeAmp modeScreen
  apply stationFlatMultiplier_synth_ae
  filter_upwards [hMem.coeFn_toLp, coefficientLp_ae c j (radialWave_memLp c hg)] with p hv hu
  change (hMem.toLp _) p = _
  rw [hv, hu]
  rfl

/-- A measurable radial weight with finite coefficient square integral gives a
valid Cartesian amplitude and the same square integral for its norm. -/
theorem stationFlatMode_multiplier
    (c : Constants) (I : Band) (j : ModeIndex) (W : ℝ → ℝ) (hW : Measurable W)
    {f : ℝ → ℝ} (hf : GramData f)
    (hInt : IntegrableOn (fun p : ℝ => (W p)^2 * (8*p/c.hbar) *
      ‖transform1 (lowerAll j.degree f) (2*p)‖^2) (Ioi 0)) :
    Amplitude (weightAmp (fun k => W ‖k‖) (modeAmp c I j f)) ∧
      normAmp (weightAmp (fun k => W ‖k‖) (modeAmp c I j f))^2 =
        ∫ p in Ioi (0 : ℝ), (W p)^2 * (8*p/c.hbar) * ‖transform1 (lowerAll j.degree f) (2*p)‖^2 := by
  obtain ⟨v, hv, hRep⟩ := stationFlatMultiplier_rep c I j W hW hf hInt
  refine ⟨amplitude_congr hRep (dialScreen_valid (synth (2*I.center) j v)), ?_⟩
  have hn : (⟪v, v⟫_ℂ).re = ‖v‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [← norm_congr hRep, normAmp, synth_pair, ite_eq_left rfl, hn,
    Real.sq_sqrt (sq_nonneg _), tip_norm_sq_integral]
  calc
    _ = ∫ p : Ioi (0 : ℝ), (W p.val)^2 * (8*p.val/c.hbar) *
        ‖transform1 (lowerAll j.degree f) (2*p.val)‖^2 ∂areaRadialMeasure := by
      apply integral_congr_ae
      filter_upwards [hv] with p hp
      rw [hp, stationFlatMultiplier_wave_norm_sq c W (lowerAll j.degree f) p.property]
    _ = _ := integral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun p => (W p)^2 * (8*p/c.hbar) * ‖transform1 (lowerAll j.degree f) (2*p)‖^2)

/-- Distinct mode labels remain orthogonal after applying the radial weight. -/
theorem stationFlatMode_multiplierOrthogonal
    (c : Constants) (I : Band) {i j : ModeIndex} (hij : i ≠ j)
    (W : ℝ → ℝ) (hW : Measurable W) {f g : ℝ → ℝ} (hf : GramData f) (hg : GramData g)
    (hIntf : IntegrableOn (fun p : ℝ => (W p)^2 * (8*p/c.hbar) *
      ‖transform1 (lowerAll i.degree f) (2*p)‖^2) (Ioi 0))
    (hIntg : IntegrableOn (fun p : ℝ => (W p)^2 * (8*p/c.hbar) *
      ‖transform1 (lowerAll j.degree g) (2*p)‖^2) (Ioi 0)) :
    pairAmp (weightAmp (fun k => W ‖k‖) (modeAmp c I i f))
      (weightAmp (fun k => W ‖k‖) (modeAmp c I j g)) = 0 := by
  obtain ⟨u, _, hu⟩ := stationFlatMultiplier_rep c I i W hW hf hIntf
  obtain ⟨v, _, hv⟩ := stationFlatMultiplier_rep c I j W hW hg hIntg
  rw [← realFrame_pair_congr hu hv, synth_pair, ite_eq_right hij]

end QG.Scalar.Measurements.Stations
