import QG.Scalar.Scattering.Radial.RadialProductFree

/-! Isometric pullback along a restricted base chart with constant Jacobian. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {φ : Y → X} {E : Set Y} {b : ℝ}

private theorem softRadialPull_productPreserving (hE : MeasurableSet E)
    (hφ : MeasurePreserving φ (ENNReal.ofReal (b ^ 2) • ν.restrict E) μ) :
    MeasurePreserving (fun z : Y × ℝ => (φ z.1, z.2))
      (ENNReal.ofReal (b ^ 2) •
        (ν.prod (volume : Measure ℝ)).restrict (Prod.fst ⁻¹' E))
      (μ.prod (volume : Measure ℝ)) := by
  let ψ (z : Y × ℝ) := (φ z.1, z.2)
  have hψ : Measurable ψ := (hφ.measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨hψ, ?_⟩
  ext s hs
  have hcut : MeasurableSet (Prod.fst ⁻¹' E : Set (Y × ℝ)) := measurable_fst hE
  rw [Measure.map_apply hψ hs, Measure.smul_apply, Measure.restrict_apply (hψ hs),
    Measure.prod_apply ((hψ hs).inter hcut), Measure.prod_apply hs,
    ← hφ.lintegral_comp (measurable_measure_prodMk_left hs), lintegral_smul_measure,
    ← lintegral_indicator hE]
  have hsection (y : Y) :
      (volume : Measure ℝ) (Prod.mk y ⁻¹' (ψ ⁻¹' s ∩ Prod.fst ⁻¹' E)) =
        E.indicator (fun x => (volume : Measure ℝ) (Prod.mk (φ x) ⁻¹' s)) y := by
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      congr 1
      ext r
      exact ⟨fun hr => hr.1, fun hr => ⟨hr, hy⟩⟩
    · rw [indicator_of_notMem hy]
      have hempty : Prod.mk y ⁻¹' (ψ ⁻¹' s ∩ Prod.fst ⁻¹' E) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ hr => hy hr.2
      rw [hempty, measure_empty]
  simp only [hsection, smul_eq_mul]

private theorem ae_of_scaled_restrict {Z : Type*} [MeasurableSpace Z]
    {m : Measure Z} {S : Set Z} (hS : MeasurableSet S) {c : ℝ≥0∞} (hc : c ≠ 0)
    {P : Z → Prop} (hP : ∀ᵐ z ∂c • m.restrict S, P z) :
    ∀ᵐ z ∂m, z ∈ S → P z :=
  (ae_restrict_iff' hS).mp ((Measure.ae_ennreal_smul_measure_iff hc).mp hP)

private theorem ae_softRadialPull_base (hb : 0 < b) (hE : MeasurableSet E)
    (hφ : MeasurePreserving φ (ENNReal.ofReal (b ^ 2) • ν.restrict E) μ)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ y ∂ν, y ∈ E → P (φ y) :=
  ae_of_scaled_restrict hE (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hb 2))
    (hφ.quasiMeasurePreserving.ae hP)

private theorem ae_softRadialPull_prod (hb : 0 < b) (hE : MeasurableSet E)
    (hφ : MeasurePreserving φ (ENNReal.ofReal (b ^ 2) • ν.restrict E) μ)
    {P : X × ℝ → Prop} (hP : ∀ᵐ z ∂μ.prod (volume : Measure ℝ), P z) :
    ∀ᵐ z ∂ν.prod (volume : Measure ℝ), z.1 ∈ E → P (φ z.1, z.2) :=
  ae_of_scaled_restrict (measurable_fst hE) (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hb 2))
    ((softRadialPull_productPreserving hE hφ).quasiMeasurePreserving.ae hP)

private def softRadialPullFun (φ : Y → X) (E : Set Y) (b : ℝ)
    (f : X × ℝ → ℂ) (z : Y × ℝ) : ℂ :=
  if z.1 ∈ E then (b : ℂ) * f (φ z.1, z.2) else 0

private theorem eLpNorm_softRadialPullFun (hb : 0 < b) (hE : MeasurableSet E)
    (hφ : MeasurePreserving φ (ENNReal.ofReal (b ^ 2) • ν.restrict E) μ)
    (f : RadialProductL2 μ) :
    eLpNorm (softRadialPullFun φ E b f) 2 (ν.prod (volume : Measure ℝ)) =
      eLpNorm f 2 (μ.prod (volume : Measure ℝ)) := by
  let ψ (z : Y × ℝ) := (φ z.1, z.2)
  have hcut : MeasurableSet (Prod.fst ⁻¹' E : Set (Y × ℝ)) := measurable_fst hE
  have hcoef : (ENNReal.ofReal (b ^ 2)) ^ (1 / (2 : ℝ≥0∞)).toReal = ‖(b : ℂ)‖ₑ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hb.le, ENNReal.ofReal_pow hb.le]
    simpa only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Nat.cast_ofNat] using
      ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) (ENNReal.ofReal b)
  change eLpNorm ((Prod.fst ⁻¹' E).indicator ((b : ℂ) • (f ∘ ψ))) 2
      (ν.prod (volume : Measure ℝ)) = _
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hcut.nullMeasurableSet, eLpNorm_const_smul, ← hcoef]
  have hmeasure := eLpNorm_smul_measure_of_ne_zero_of_ne_top
    (μ := (ν.prod (volume : Measure ℝ)).restrict (Prod.fst ⁻¹' E)) (p := 2) (f := f ∘ ψ)
    (by norm_num) ENNReal.ofNat_ne_top (ENNReal.ofReal (b ^ 2))
  simp only [smul_eq_mul] at hmeasure
  rw [← hmeasure]
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
    (softRadialPull_productPreserving hE hφ)

private theorem memLp_softRadialPullFun (hb : 0 < b) (hE : MeasurableSet E)
    (hφ : MeasurePreserving φ (ENNReal.ofReal (b ^ 2) • ν.restrict E) μ)
    (f : RadialProductL2 μ) :
    MemLp (softRadialPullFun φ E b f) 2 (ν.prod (volume : Measure ℝ)) := by
  rw [memLp_iff, eLpNorm_softRadialPullFun hb hE hφ]
  exact (Lp.memLp f).eLpNorm_lt_top

private def softRadialPullValue (hb : 0 < b) (hE : MeasurableSet E)
    (hφ : MeasurePreserving φ (ENNReal.ofReal (b ^ 2) • ν.restrict E) μ)
    (f : RadialProductL2 μ) : RadialProductL2 ν :=
  (memLp_softRadialPullFun hb hE hφ f).toLp _

private theorem softRadialPullValue_ae (hb : 0 < b) (hE : MeasurableSet E)
    (hφ : MeasurePreserving φ (ENNReal.ofReal (b ^ 2) • ν.restrict E) μ)
    (f : RadialProductL2 μ) :
    softRadialPullValue hb hE hφ f =ᵐ[ν.prod (volume : Measure ℝ)] softRadialPullFun φ E b f :=
  (memLp_softRadialPullFun hb hE hφ f).coeFn_toLp

/-- Pull back on the measured part of the base and extend by zero. The
amplitude factor is the positive square root of the constant Jacobian. -/
def softRadialPull (hb : 0 < b) (hE : MeasurableSet E)
    (hφ : MeasurePreserving φ (ENNReal.ofReal (b ^ 2) • ν.restrict E) μ) :
    RadialProductL2 μ →ₗᵢ[ℂ] RadialProductL2 ν where
  toFun := softRadialPullValue hb hE hφ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [softRadialPullValue_ae hb hE hφ (f + g),
      softRadialPullValue_ae hb hE hφ f, softRadialPullValue_ae hb hE hφ g,
      Lp.coeFn_add (softRadialPullValue hb hE hφ f) (softRadialPullValue hb hE hφ g),
      ae_softRadialPull_prod hb hE hφ (Lp.coeFn_add f g)] with z hfg hf hg hout hin
    rw [hfg, hout, Pi.add_apply, hf, hg]
    by_cases hz : z.1 ∈ E
    · simp only [softRadialPullFun, ite_eq_left hz, hin hz, Pi.add_apply, mul_add]
    · simp only [softRadialPullFun, ite_eq_right hz, add_zero]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [softRadialPullValue_ae hb hE hφ (c • f), softRadialPullValue_ae hb hE hφ f,
      Lp.coeFn_smul c (softRadialPullValue hb hE hφ f),
      ae_softRadialPull_prod hb hE hφ (Lp.coeFn_smul c f)] with z hcf hf hout hin
    simp only [RingHom.id_apply]
    rw [hcf, hout, Pi.smul_apply, hf]
    by_cases hz : z.1 ∈ E
    · simp only [softRadialPullFun, ite_eq_left hz, hin hz, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [softRadialPullFun, ite_eq_right hz, smul_zero]
  norm_map' f := by
    change ‖(memLp_softRadialPullFun hb hE hφ f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_softRadialPullFun hb hE hφ]

theorem softRadialPull_ae (hb : 0 < b) (hE : MeasurableSet E)
    (hφ : MeasurePreserving φ (ENNReal.ofReal (b ^ 2) • ν.restrict E) μ)
    (f : RadialProductL2 μ) :
    ∀ᵐ z ∂ν.prod (volume : Measure ℝ), softRadialPull hb hE hφ f z =
      if z.1 ∈ E then (b : ℂ) * f (φ z.1, z.2) else 0 :=
  softRadialPullValue_ae hb hE hφ f

private theorem ae_softRadialPull_section (hb : 0 < b) (hE : MeasurableSet E)
    (hφ : MeasurePreserving φ (ENNReal.ofReal (b ^ 2) • ν.restrict E) μ)
    (f : RadialProductL2 μ) :
    ∀ᵐ y ∂ν, radialSection (softRadialPull hb hE hφ f) y =
      if y ∈ E then (b : ℂ) • radialSection f (φ y) else 0 := by
  have hprod : softRadialPull hb hE hφ f =ᵐ[ν.prod (volume : Measure ℝ)] softRadialPullFun φ E b f :=
    softRadialPull_ae hb hE hφ f
  filter_upwards [ae_radialSection_coe (Lp.memLp (softRadialPull hb hE hφ f)),
    ae_softRadialPull_base hb hE hφ (ae_radialSection_coe (Lp.memLp f)),
    Measure.ae_ae_eq_curry_of_prod hprod] with y hout hin hpull
  by_cases hy : y ∈ E
  · rw [ite_eq_left hy]
    apply Lp.ext
    filter_upwards [hout, hin hy, hpull, Lp.coeFn_smul (b : ℂ) (radialSection f (φ y))]
      with r ho hi hp hs
    rw [ho, hs, Pi.smul_apply, hi]
    simpa only [Function.curry, softRadialPullFun, ite_eq_left hy, smul_eq_mul] using hp
  · rw [ite_eq_right hy]
    apply Lp.ext
    filter_upwards [hout, hpull, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))]
      with r ho hp hz
    rw [ho, hz]
    simpa only [Function.curry, softRadialPullFun, ite_eq_right hy, Pi.zero_apply] using hp

/-- Base change intertwines free conjugation of an arbitrary bounded scalar
radial operator, with the velocity composed with the base chart. -/
theorem softRadialPull_conjugate (hb : 0 < b) (hE : MeasurableSet E)
    (hφ : MeasurePreserving φ (ENNReal.ofReal (b ^ 2) • ν.restrict E) μ)
    (ϑ : Cutoff) {v : X → Space3} (hv : Measurable v)
    (T : RadialScalarL2 →L[ℂ] RadialScalarL2) (t : ℝ) (f : RadialProductL2 μ) :
    softRadialPull hb hE hφ (productRadialConjugate ϑ hv T t f) =
      productRadialConjugate ϑ (hv.comp hφ.measurable) T t (softRadialPull hb hE hφ f) := by
  let g := productRadialConjugate ϑ hv T t f
  let f' := softRadialPull hb hE hφ f
  let g' := productRadialConjugate ϑ (hv.comp hφ.measurable) T t f'
  change softRadialPull hb hE hφ g = g'
  apply (radialFubini ν).injective
  apply Lp.ext
  filter_upwards [ae_radialFubini (softRadialPull hb hE hφ g), ae_radialFubini g',
    ae_softRadialPull_section hb hE hφ g, ae_softRadialPull_section hb hE hφ f,
    ae_softRadialPull_base hb hE hφ (ae_productRadialConjugate_section ϑ hv T t f),
    ae_productRadialConjugate_section ϑ (hv.comp hφ.measurable) T t f']
    with y hleft hright hg hf hsrc htgt
  change (radialFubini ν (softRadialPull hb hE hφ g)) y = (radialFubini ν g') y
  rw [hleft, hright, hg, htgt]
  change (if y ∈ E then (b : ℂ) • radialSection g (φ y) else 0) =
    freeRadialPhase ϑ (v (φ y)) (-t) (T (freeRadialPhase ϑ (v (φ y)) t (radialSection f' y)))
  have hf' : radialSection f' y = if y ∈ E then (b : ℂ) • radialSection f (φ y) else 0 := hf
  rw [hf']
  by_cases hy : y ∈ E
  · have hsrc' : radialSection g (φ y) = freeRadialPhase ϑ (v (φ y)) (-t)
        (T (freeRadialPhase ϑ (v (φ y)) t (radialSection f (φ y)))) := hsrc hy
    simp only [ite_eq_left hy, hsrc', map_smul]
  · simp only [ite_eq_right hy, map_zero]

end QG.Scalar.Scattering
