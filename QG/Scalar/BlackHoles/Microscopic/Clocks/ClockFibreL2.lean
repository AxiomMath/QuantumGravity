import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini

/-! Hilbert-valued sections of the original product measure. This extends the scalar
measurable-distance and Tonelli construction. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Topology InnerProductSpace
open private ennreal_rpow_two eLpNorm_two_pow memLp_two_iff measurable_of_dist_right
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini

namespace QG.Scalar.Microscopic.ClockFibreL2

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

local instance fibreMeasurableSpace : MeasurableSpace (Lp H 2 ν) := borel _
local instance fibreBorelSpace : BorelSpace (Lp H 2 ν) := ⟨rfl⟩

/-- The section, with value zero on the exceptional set where it is outside L². -/
def fibreSection (ν : Measure Y) (f : X × Y → H) (x : X) : (Lp H 2 ν) :=
  if h : MemLp (fun y => f (x, y)) 2 ν then h.toLp _ else 0

omit [MeasurableSpace X] [NormedSpace ℂ H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
theorem fibreSection_of_memLp {f : X × Y → H} {x : X}
    (h : MemLp (fun y => f (x, y)) 2 ν) :
    fibreSection ν f x = h.toLp _ := dite_eq_left h

omit [NormedSpace ℂ H] in
private theorem measurable_fibreSection [SFinite ν] [IsSeparable ν] {f : X × Y → H} (hf : Measurable f) :
    Measurable (fibreSection ν f) := by
  have hslice (x : X) : Measurable (fun y => f (x, y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hmem : MeasurableSet {x | MemLp (fun y => f (x, y)) 2 ν} := by
    simp_rw [memLp_two_iff (hslice _).aestronglyMeasurable]
    exact measurableSet_lt ((hf.enorm.pow_const _).lintegral_prod_right') measurable_const
  refine measurable_of_dist_right fun g => ?_
  let d (z : X × Y) := f z - g z.2
  have hd : Measurable d := hf.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  let H (x : X) := ∫⁻ y : Y, ‖d (x, y)‖ₑ ^ (2 : ℕ) ∂ν
  have hH : Measurable H := (hd.enorm.pow_const _).lintegral_prod_right'
  have hm : Measurable (fun x => ((H x) ^ ((2 : ℝ)⁻¹)).toReal) :=
    (hH.pow_const _).ennreal_toReal
  have heq : (fun x => dist (fibreSection ν f x) g) =
      {x | MemLp (fun y => f (x, y)) 2 ν}.piecewise
        (fun x => ((H x) ^ ((2 : ℝ)⁻¹)).toReal) (fun _ => dist 0 g) := by
    funext x
    by_cases hx : MemLp (fun y => f (x, y)) 2 ν
    · have hx' : x ∈ {x | MemLp (fun y => f (x, y)) 2 ν} := hx
      rw [piecewise_eq_of_mem _ _ _ hx', fibreSection_of_memLp hx, Lp.dist_def]
      have hdist : eLpNorm (⇑(hx.toLp fun y => f (x, y)) - ⇑g) 2 ν =
          eLpNorm (fun y => d (x, y)) 2 ν :=
        eLpNorm_congr_ae (hx.coeFn_toLp.sub ae_eq_rfl)
      have hdx : AEStronglyMeasurable (fun y => d (x, y)) ν :=
        (hd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [hdist, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top hdx]
      simp only [H, ENNReal.toReal_ofNat, ennreal_rpow_two, one_div]
    · have hx' : x ∉ {x | MemLp (fun y => f (x, y)) 2 ν} := hx
      rw [piecewise_eq_of_notMem _ _ _ hx']
      simp [fibreSection, hx]
  rw [heq]
  exact hm.piecewise hmem measurable_const

section Product

variable [SFinite ν]

omit [NormedSpace ℂ H] [SecondCountableTopology H] in
theorem ae_memLp_fibreSection {f : X × Y → H} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
  let K (x : X) := ∫⁻ y : Y, ‖f (x, y)‖ₑ ^ (2 : ℕ) ∂ν
  have hm : AEMeasurable K μ :=
    ((hf.aestronglyMeasurable.aemeasurable.enorm.pow_const _).lintegral_prod_right')
  have hfin : (∫⁻ x, K x ∂μ) < ∞ := by
    rw [← lintegral_prod _ (hf.aestronglyMeasurable.aemeasurable.enorm.pow_const _)]
    exact (memLp_two_iff hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, ae_lt_top' hm hfin.ne] with x hs hk
  exact (memLp_two_iff hs).mpr hk

omit [NormedSpace ℂ H] [SecondCountableTopology H] in
theorem ae_fibreSection_coe {f : X × Y → H} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, ⇑(fibreSection ν f x) =ᵐ[ν] fun y => f (x, y) := by
  filter_upwards [ae_memLp_fibreSection hf] with x hx
  rw [fibreSection_of_memLp hx]
  exact hx.coeFn_toLp

omit [NormedSpace ℂ H] [SecondCountableTopology H] in
theorem fibreSection_congr {f g : X × Y → H} (hf : MemLp f 2 (μ.prod ν))
    (hg : MemLp g 2 (μ.prod ν)) (h : f =ᵐ[μ.prod ν] g) :
    fibreSection ν f =ᵐ[μ] fibreSection ν g := by
  filter_upwards [ae_fibreSection_coe hf, ae_fibreSection_coe hg,
    Measure.ae_ae_eq_curry_of_prod h] with x hfx hgx hx
  exact Lp.ext ((hfx.trans hx).trans hgx.symm)

variable [IsSeparable ν]

omit [NormedSpace ℂ H] in
private theorem memLp_fibreSection {f : X × Y → H} (hf : MemLp f 2 (μ.prod ν)) :
    MemLp (fibreSection ν f) 2 μ := by
  have hrep : MemLp hf.aestronglyMeasurable.mk 2 (μ.prod ν) :=
    hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk
  have hm : AEStronglyMeasurable (fibreSection ν f) μ :=
    AEStronglyMeasurable.congr
      ((measurable_fibreSection hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable).aestronglyMeasurable)
      (fibreSection_congr hf hrep hf.aestronglyMeasurable.ae_eq_mk).symm
  apply (memLp_two_iff hm).mpr
  calc
    _ = ∫⁻ x, ∫⁻ y : Y, ‖f (x, y)‖ₑ ^ (2 : ℕ) ∂ν ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_memLp_fibreSection hf] with x hx
      rw [fibreSection_of_memLp hx, Lp.enorm_toLp, eLpNorm_two_pow hx.aestronglyMeasurable]
    _ = ∫⁻ z : X × Y, ‖f z‖ₑ ^ (2 : ℕ) ∂μ.prod ν :=
      (lintegral_prod _ (hf.aestronglyMeasurable.aemeasurable.enorm.pow_const _)).symm
    _ < ∞ := (memLp_two_iff hf.aestronglyMeasurable).mp hf

omit [NormedSpace ℂ H] in
private theorem norm_fibreSection_toLp (f : Lp H 2 (μ.prod ν)) :
    ‖(memLp_fibreSection (Lp.memLp f)).toLp (fibreSection ν f)‖ = ‖f‖ := by
  let H := (memLp_fibreSection (Lp.memLp f)).toLp (fibreSection ν f)
  have heq : ‖H‖ₑ ^ (2 : ℕ) = ‖f‖ₑ ^ (2 : ℕ) := by
    rw [Lp.enorm_toLp, eLpNorm_two_pow (memLp_fibreSection (Lp.memLp f)).aestronglyMeasurable,
      Lp.enorm_def f, eLpNorm_two_pow (Lp.aestronglyMeasurable f),
      lintegral_prod _ ((Lp.aestronglyMeasurable f).aemeasurable.enorm.pow_const _)]
    apply lintegral_congr_ae
    filter_upwards [ae_memLp_fibreSection (Lp.memLp f)] with x hx
    rw [fibreSection_of_memLp hx, Lp.enorm_toLp, eLpNorm_two_pow hx.aestronglyMeasurable]
  have hs := congrArg ENNReal.toReal heq
  simp only [ENNReal.toReal_pow, toReal_enorm] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

private def productCurry (f : Lp H 2 (μ.prod ν)) : Lp (Lp H 2 ν) 2 μ :=
  (memLp_fibreSection (Lp.memLp f)).toLp (fibreSection ν f)

omit [NormedSpace ℂ H] in
private theorem ae_productCurry (f : Lp H 2 (μ.prod ν)) :
    productCurry f =ᵐ[μ] fibreSection ν f :=
  (memLp_fibreSection (Lp.memLp f)).coeFn_toLp

/-- Taking the original product section is a linear isometry. -/
def productCurryₗᵢ : Lp H 2 (μ.prod ν) →ₗᵢ[ℂ] Lp (Lp H 2 ν) 2 μ where
  toFun := productCurry
  map_add' f g := by
    apply Lp.ext
    filter_upwards [ae_productCurry (f + g), ae_productCurry f, ae_productCurry g,
      Lp.coeFn_add (productCurry f) (productCurry g),
      ae_fibreSection_coe (Lp.memLp (f + g)), ae_fibreSection_coe (Lp.memLp f),
      ae_fibreSection_coe (Lp.memLp g), Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_add f g)]
      with x hfg hf hg hadd hsfg hsf hsg hsadd
    change productCurry (f + g) x = (productCurry f + productCurry g) x
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    apply Lp.ext
    filter_upwards [hsfg, hsf, hsg, hsadd, Lp.coeFn_add (fibreSection ν f x) (fibreSection ν g x)]
      with y h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, h₃, h₅, Pi.add_apply]
    exact h₄
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [ae_productCurry (c • f), ae_productCurry f, Lp.coeFn_smul c (productCurry f),
      ae_fibreSection_coe (Lp.memLp (c • f)), ae_fibreSection_coe (Lp.memLp f),
      Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_smul c f)]
      with x hcf hf hsmul hscf hsf hssmul
    change productCurry (c • f) x = (c • productCurry f) x
    rw [hcf, hsmul, Pi.smul_apply, hf]
    apply Lp.ext
    filter_upwards [hscf, hsf, hssmul, Lp.coeFn_smul c (fibreSection ν f x)]
      with y h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₄, Pi.smul_apply]
    exact h₃
  norm_map' := norm_fibreSection_toLp

theorem ae_productCurry_coe (f : Lp H 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, ⇑(productCurryₗᵢ f x) =ᵐ[ν] fun y => f (x, y) := by
  filter_upwards [ae_productCurry f, ae_fibreSection_coe (Lp.memLp f)] with x hx hcoe
  exact hx.symm ▸ hcoe

end Product
end QG.Scalar.Microscopic.ClockFibreL2
