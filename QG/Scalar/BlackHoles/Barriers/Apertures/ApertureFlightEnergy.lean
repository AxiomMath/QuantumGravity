import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticalSquare

/-! Plancherel and the separate energy of the sharp optical channels. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel.BH
open QG.Canonical.OpticalFourier (analysis synthesis analysis_memLp synthesis_memLp)
open QG.Canonical.ReleasedColumn (flightWaves storeWave releaseWave frequencyCut promptWaves)
open scoped FourierTransform ENNReal InnerProductSpace

namespace QG.Scalar.Barriers

/-- Squared norm of an aperture wave on the full Lebesgue line. -/
def apertureWaveEnergy (g : Wave) : ℝ := ∫ v, ‖g v‖^2

private theorem apertureWaveEnergy_congr {f g : Wave} (h : f =ᵐ[volume] g) :
    apertureWaveEnergy f = apertureWaveEnergy g :=
  integral_congr_ae (h.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx)

private theorem apertureWaveEnergy_Lp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    apertureWaveEnergy f = ‖f‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have h (x : ℝ) : ⟪f x, f x⟫_ℂ = (↑(‖f x‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp_rw [h, integral_complex_ofReal]
  rfl

private theorem apertureWaveEnergy_toLp {f : Wave} (hf : MemLp f 2 volume) :
    apertureWaveEnergy f = ‖hf.toLp f‖^2 :=
  (apertureWaveEnergy_congr hf.coeFn_toLp.symm).trans (apertureWaveEnergy_Lp _)

private theorem apertureWaveEnergy_scale (f : Lp ℂ 2 (volume : Measure ℝ)) :
    apertureWaveEnergy (fun x => (Real.sqrt (2*Real.pi))⁻¹ • f (x/(2*Real.pi))) =
      apertureWaveEnergy f := by
  set c : ℝ := 2*Real.pi with hc
  have hc₀ : 0 < c := by rw [hc]; positivity
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc₀
  let g := fun x : ℝ => ‖f x‖^2
  have hm : Measure.map (fun x : ℝ => x/c) volume = ENNReal.ofReal c • volume := by
    simpa [div_eq_mul_inv, smul_eq_mul, mul_comm, abs_of_pos hc₀] using
      (Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hc₀.ne'))
  have hgm : AEStronglyMeasurable g (Measure.map (fun x : ℝ => x/c) volume) := by
    rw [hm]
    have hh : AEStronglyMeasurable g volume :=
      (continuous_norm.pow 2).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
    exact hh.smul_measure (c := ENNReal.ofReal c)
  have hmap := integral_map
    (show AEMeasurable (fun x : ℝ => x/c) volume from (by fun_prop : Continuous _).aemeasurable)
    hgm
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal hc₀.le] at hmap
  calc
    _ = ∫ x, c⁻¹ * g (x/c) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow,
        inv_pow, Real.sq_sqrt hc₀.le]
    _ = c⁻¹ * (∫ x, g (x/c)) := integral_const_mul _ _
    _ = _ := by rw [← hmap, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]; rfl

theorem aperture_synthesis_energy {f : Wave} (hf : MemLp f 2 volume) :
    apertureWaveEnergy (synthesis f) = apertureWaveEnergy f := by
  rw [synthesis, dite_eq_left hf]
  change apertureWaveEnergy (fun x => (Real.sqrt (2*Real.pi))⁻¹ •
    (Lp.fourierTransformₗᵢ ℝ ℂ (hf.toLp f)) (x/(2*Real.pi))) = _
  rw [apertureWaveEnergy_scale, apertureWaveEnergy_Lp, LinearIsometryEquiv.norm_map,
    apertureWaveEnergy_toLp hf]

theorem aperture_analysis_energy {f : Wave} (hf : MemLp f 2 volume) :
    apertureWaveEnergy (analysis f) = apertureWaveEnergy f := by
  rw [analysis, dite_eq_left hf]
  change apertureWaveEnergy (fun x => (Real.sqrt (2*Real.pi))⁻¹ •
    ((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hf.toLp f)) (x/(2*Real.pi))) = _
  rw [apertureWaveEnergy_scale, apertureWaveEnergy_Lp, LinearIsometryEquiv.norm_map,
    apertureWaveEnergy_toLp hf]

private theorem integrate_energy_pair {f g : Wave}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    apertureWaveEnergy f + apertureWaveEnergy g = ∫ v, ‖f v‖^2 + ‖g v‖^2 :=
  (integral_add ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)).symm

theorem aperture_mask_energy {f : Wave} (hf : MemLp f 2 volume)
    {D : Set ℝ} (hD : MeasurableSet D) :
    apertureWaveEnergy (frequencyCut D f) + apertureWaveEnergy (frequencyCut Dᶜ f) =
      apertureWaveEnergy f := by
  unfold frequencyCut
  rw [integrate_energy_pair (hf.indicator hD.nullMeasurableSet)
    (hf.indicator hD.compl.nullMeasurableSet)]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ∈ D <;> simp [hv]

variable {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag} {s : Schedule}
  {b : QG.Canonical.Aperture.Travel E s}

private theorem aperture_release_store_energy (L : QG.Canonical.BH.Labelled E l)
    (u : ℝ) {g : Wave} (hg : MemLp g 2 volume) :
    apertureWaveEnergy (releaseWave L u g) + apertureWaveEnergy (storeWave L u g) =
      apertureWaveEnergy g := by
  let a := fun v => QG.Canonical.BH.releaseAngle L.A L.law.p (u/M l) v
  let f := fun v => Real.sin (a v) • synthesis g v
  have ha : Continuous a := by
    have hp : Continuous L.law.p := by
      convert (continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).sub
        (L.law.prompt.2.1 0).continuous using 1
      ext v
      simp
    have hθ := (L.A.turnOn.1.2.1 0).continuous
    dsimp [a, QG.Canonical.BH.releaseAngle]
    fun_prop
  have hf : MemLp f 2 volume := QG.Canonical.OpticalFourier.window_memLp
    (Real.continuous_sin.comp ha) (fun _ => Real.abs_sin_le_one _) (synthesis_memLp hg)
  change apertureWaveEnergy (analysis f) + apertureWaveEnergy (storeWave L u g) = _
  rw [aperture_analysis_energy hf, integrate_energy_pair hf
    (QG.Canonical.ReleasedColumn.storeWave_memLp L u hg), ← aperture_synthesis_energy hg]
  apply integral_congr_ae
  filter_upwards with v
  change ‖Real.sin (a v) • synthesis g v‖^2 + ‖Real.cos (a v) • synthesis g v‖^2 = _
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← add_mul,
    Real.sin_sq_add_cos_sq, one_mul]

/-- The five outgoing rows preserve the incoming full-line wave energy
at every working age, including both sharply rejected parts and storage. -/
theorem aperture_flight_energy (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T)
    (hy : QG.Canonical.Aperture.lossless y) {u : ℝ}
    (hu : QG.Canonical.ReleasedColumn.workingAge l u) {g : Wave} (hg : MemLp g 2 volume) :
    (∑ a : Fin 5, apertureWaveEnergy (flightWaves L y D T u g a)) = apertureWaveEnergy g := by
  let f := releaseWave L u g
  let v := synthesis (frequencyCut D f)
  let p := fun x => (QG.Canonical.Aperture.optics y (u/M l) v x).1
  let q := fun x => (QG.Canonical.Aperture.optics y (u/M l) v x).2
  have hf : MemLp f 2 volume := QG.Canonical.ReleasedColumn.releaseWave_memLp L u hg
  have hv : MemLp v 2 volume := synthesis_memLp (hf.indicator hD.nullMeasurableSet)
  have ⟨hpos, he⟩ := hy (u/M l) hu
  obtain ⟨hp, hq⟩ := aperture_optical_memLp y hpos hv
  have hpq : apertureWaveEnergy p + apertureWaveEnergy q = apertureWaveEnergy v :=
    (integrate_energy_pair hp hq).trans (he v hv)
  rw [Fin.sum_univ_five]
  change apertureWaveEnergy (frequencyCut T (analysis p)) + apertureWaveEnergy (analysis q) +
    apertureWaveEnergy (frequencyCut Tᶜ (analysis p)) + apertureWaveEnergy (frequencyCut Dᶜ f) +
    apertureWaveEnergy (storeWave L u g) = _
  calc
    _ = (apertureWaveEnergy (frequencyCut T (analysis p)) +
        apertureWaveEnergy (frequencyCut Tᶜ (analysis p))) + apertureWaveEnergy (analysis q) +
        apertureWaveEnergy (frequencyCut Dᶜ f) + apertureWaveEnergy (storeWave L u g) := by ring
    _ = _ := by
      rw [aperture_mask_energy (analysis_memLp hp) hT, aperture_analysis_energy hp,
        aperture_analysis_energy hq, hpq]
      have hvE : apertureWaveEnergy v = apertureWaveEnergy (frequencyCut D f) :=
        aperture_synthesis_energy (hf.indicator hD.nullMeasurableSet)
      rw [hvE, aperture_mask_energy hf hD]
      exact aperture_release_store_energy L u hg

/-- The prompt passes through the same lossless ports and travel mask
without a release multiplier or stored component. -/
theorem aperture_prompt_energy (y : QG.Canonical.Aperture.Optics b l) {T : Set ℝ}
    (hT : MeasurableSet T) (hy : QG.Canonical.Aperture.lossless y) {u : ℝ}
    (hu : QG.Canonical.ReleasedColumn.workingAge l u) {g : Wave} (hg : MemLp g 2 volume) :
    (∑ a : Fin 5, apertureWaveEnergy (promptWaves y T u g a)) = apertureWaveEnergy g := by
  let v := synthesis g
  let p := fun x => (QG.Canonical.Aperture.optics y (u/M l) v x).1
  let q := fun x => (QG.Canonical.Aperture.optics y (u/M l) v x).2
  have hv : MemLp v 2 volume := synthesis_memLp hg
  have ⟨hpos, he⟩ := hy (u/M l) hu
  obtain ⟨hp, hq⟩ := aperture_optical_memLp y hpos hv
  have hpq : apertureWaveEnergy p + apertureWaveEnergy q = apertureWaveEnergy v :=
    (integrate_energy_pair hp hq).trans (he v hv)
  rw [Fin.sum_univ_five]
  change apertureWaveEnergy (frequencyCut T (analysis p)) + apertureWaveEnergy (analysis q) +
    apertureWaveEnergy (frequencyCut Tᶜ (analysis p)) + apertureWaveEnergy 0 +
    apertureWaveEnergy 0 = _
  have hz : apertureWaveEnergy (0 : Wave) = 0 := by simp [apertureWaveEnergy]
  rw [hz, add_zero, add_zero, add_right_comm, aperture_mask_energy (analysis_memLp hp) hT,
    aperture_analysis_energy hp, aperture_analysis_energy hq, hpq]
  exact aperture_synthesis_energy hg

end QG.Scalar.Barriers
