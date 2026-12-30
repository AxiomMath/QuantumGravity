import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceCoefficients
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Cartesian Hilbert-valued Fubini for the positive-particle source.
The measurable-distance and Tonelli argument extends the one-dimensional
fibre construction in `QG.Scalar.Scattering.Radial.RadialProduct`. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Topology InnerProductSpace
open QG.ScalarModel

namespace QG.Scalar.Binding.BindingSourceFubini

local instance complexSecondCountableTopology : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.isEmbedding.secondCountableTopology

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

local instance fibreMeasurableSpace : MeasurableSpace (Lp ℂ 2 ν) := borel _
local instance fibreBorelSpace : BorelSpace (Lp ℂ 2 ν) := ⟨rfl⟩

private theorem ennreal_rpow_two (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := by
  simpa only [Nat.cast_ofNat] using (ENNReal.rpow_natCast a 2)

private theorem eLpNorm_two_pow {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {m : Measure A} {f : A → E} (hf : AEStronglyMeasurable f m) :
    eLpNorm f 2 m ^ (2 : ℕ) = ∫⁻ a, ‖f a‖ₑ ^ (2 : ℕ) ∂m := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hf, ENNReal.toReal_ofNat]
  simpa only [ennreal_rpow_two] using
    (lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := f) (μ := m) (by norm_num : (0 : ℝ) < 2)).symm

private theorem memLp_two_iff {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {m : Measure A} {f : A → E} (hf : AEStronglyMeasurable f m) :
    MemLp f 2 m ↔ (∫⁻ a, ‖f a‖ₑ ^ (2 : ℕ) ∂m) < ∞ := by
  rw [memLp_iff, ← eLpNorm_two_pow hf]
  simp

/-- The scalar section, with value zero on the exceptional set where it is outside L². -/
def fibreSection (ν : Measure Y) (f : X × Y → ℂ) (x : X) : (Lp ℂ 2 ν) :=
  if h : MemLp (fun y => f (x, y)) 2 ν then h.toLp _ else 0

omit [MeasurableSpace X] in
theorem fibreSection_of_memLp {f : X × Y → ℂ} {x : X}
    (h : MemLp (fun y => f (x, y)) 2 ν) :
    fibreSection ν f x = h.toLp _ := dite_eq_left h

private theorem measurable_of_dist_right {A E : Type*} [MeasurableSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : A → E} (h : ∀ e, Measurable (fun a => dist (f a) e)) : Measurable f := by
  apply measurable_of_isOpen
  intro s hs
  let I := {p : E × ℝ // Metric.ball p.1 p.2 ⊆ s}
  let B (i : I) := Metric.ball i.val.1 i.val.2
  have hcover : (⋃ i, B i) = s := by
    refine iUnion_subset (fun i => i.property) |>.antisymm ?_
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs x hx
    exact mem_iUnion.mpr ⟨⟨(x, r), hsub⟩, Metric.mem_ball_self hr⟩
  obtain ⟨J, hJ, heq⟩ := TopologicalSpace.isOpen_iUnion_countable B
    (fun _ => Metric.isOpen_ball)
  rw [← hcover, ← heq, preimage_iUnion₂]
  exact MeasurableSet.biUnion hJ fun i _ => measurableSet_lt (h i.val.1) measurable_const

private theorem measurable_fibreSection [SFinite ν] [IsSeparable ν] {f : X × Y → ℂ} (hf : Measurable f) :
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

theorem ae_memLp_fibreSection {f : X × Y → ℂ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
  let K (x : X) := ∫⁻ y : Y, ‖f (x, y)‖ₑ ^ (2 : ℕ) ∂ν
  have hm : AEMeasurable K μ :=
    ((hf.aestronglyMeasurable.aemeasurable.enorm.pow_const _).lintegral_prod_right')
  have hfin : (∫⁻ x, K x ∂μ) < ∞ := by
    rw [← lintegral_prod _ (hf.aestronglyMeasurable.aemeasurable.enorm.pow_const _)]
    exact (memLp_two_iff hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, ae_lt_top' hm hfin.ne] with x hs hk
  exact (memLp_two_iff hs).mpr hk

theorem ae_fibreSection_coe {f : X × Y → ℂ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, ⇑(fibreSection ν f x) =ᵐ[ν] fun y => f (x, y) := by
  filter_upwards [ae_memLp_fibreSection hf] with x hx
  rw [fibreSection_of_memLp hx]
  exact hx.coeFn_toLp

theorem fibreSection_congr {f g : X × Y → ℂ} (hf : MemLp f 2 (μ.prod ν))
    (hg : MemLp g 2 (μ.prod ν)) (h : f =ᵐ[μ.prod ν] g) :
    fibreSection ν f =ᵐ[μ] fibreSection ν g := by
  filter_upwards [ae_fibreSection_coe hf, ae_fibreSection_coe hg,
    Measure.ae_ae_eq_curry_of_prod h] with x hfx hgx hx
  exact Lp.ext ((hfx.trans hx).trans hgx.symm)

variable [IsSeparable ν]

private theorem memLp_fibreSection {f : X × Y → ℂ} (hf : MemLp f 2 (μ.prod ν)) :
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

private theorem norm_fibreSection_toLp (f : Lp ℂ 2 (μ.prod ν)) :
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

private def productCurry (f : Lp ℂ 2 (μ.prod ν)) : Lp (Lp ℂ 2 ν) 2 μ :=
  (memLp_fibreSection (Lp.memLp f)).toLp (fibreSection ν f)

private theorem ae_productCurry (f : Lp ℂ 2 (μ.prod ν)) :
    productCurry f =ᵐ[μ] fibreSection ν f :=
  (memLp_fibreSection (Lp.memLp f)).coeFn_toLp

private def productCurryₗᵢ : Lp ℂ 2 (μ.prod ν) →ₗᵢ[ℂ] Lp (Lp ℂ 2 ν) 2 μ where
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

private theorem indicatorConstLp_mem_range_productCurry {s : Set X}
    (hs : MeasurableSet s) (hμs : μ s < ∞) (c : (Lp ℂ 2 ν)) :
    indicatorConstLp 2 hs hμs.ne c ∈ range (productCurryₗᵢ (μ := μ) (ν := ν)) := by
  let F (z : X × Y) := (Prod.fst ⁻¹' s).indicator (fun w : X × Y => c w.2) z
  have hF : Measurable F :=
    ((Lp.stronglyMeasurable c).measurable.comp measurable_snd).indicator
      (measurable_fst hs)
  have hSlice (x : X) :
      (∫⁻ y : Y, ‖F (x, y)‖ₑ ^ (2 : ℕ) ∂ν) =
        s.indicator (fun _ => ‖c‖ₑ ^ (2 : ℕ)) x := by
    by_cases hx : x ∈ s
    · have hFx (y : Y) : F (x, y) = c y := indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' s from hx) _
      simp_rw [hFx, indicator_of_mem hx, ← eLpNorm_two_pow (Lp.aestronglyMeasurable c), Lp.enorm_def]
    · have hFx (y : Y) : F (x, y) = 0 := indicator_of_notMem (show (x, y) ∉ Prod.fst ⁻¹' s from hx) _
      simp [hFx, indicator_of_notMem hx]
  have hf : MemLp F 2 (μ.prod ν) := by
    apply (memLp_two_iff hF.aestronglyMeasurable).mpr
    rw [lintegral_prod _ ((hF.enorm.pow_const _).aemeasurable)]
    simp_rw [hSlice]
    rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (enorm_lt_top (x := c))) hμs
  refine ⟨hf.toLp F, ?_⟩
  change productCurry (hf.toLp F) = _
  apply Lp.ext
  filter_upwards [ae_productCurry (hf.toLp F),
    fibreSection_congr (Lp.memLp (hf.toLp F)) hf hf.coeFn_toLp, ae_fibreSection_coe hf,
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c)]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₄]
  apply Lp.ext
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    filter_upwards [h₃] with y hy
    exact hy.trans (indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' s from hx) _)
  · rw [indicator_of_notMem hx]
    filter_upwards [h₃, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := ν)] with y hy hz
    exact hy.trans ((indicator_of_notMem (show (x, y) ∉ Prod.fst ⁻¹' s from hx) _).trans hz.symm)

private theorem productCurry_surjective : Function.Surjective (productCurryₗᵢ (μ := μ) (ν := ν)) := by
  have hClosed : IsClosed (range (productCurryₗᵢ (μ := μ) (ν := ν))) :=
    productCurryₗᵢ.isometry.antilipschitzWith.isClosed_range productCurryₗᵢ.isometry.uniformContinuous
  refine fun g => Lp.induction (p := 2) ENNReal.ofNat_ne_top
    (fun u => u ∈ range (productCurryₗᵢ (μ := μ) (ν := ν))) ?_ ?_ hClosed g
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact indicatorConstLp_mem_range_productCurry hs hμs c
  · rintro f g hf hg _ ⟨u, hu⟩ ⟨v, hv⟩
    rw [← hu, ← hv]
    exact ⟨u + v, map_add _ _ _⟩

/-- The unitary curried representation of scalar product L² over a separable fibre measure. -/
def productFubini (μ : Measure X) (ν : Measure Y) [SFinite ν] [IsSeparable ν] :
    Lp ℂ 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp (Lp ℂ 2 ν) 2 μ :=
  LinearIsometryEquiv.ofSurjective (productCurryₗᵢ (μ := μ) (ν := ν)) productCurry_surjective

theorem ae_productFubini (f : Lp ℂ 2 (μ.prod ν)) :
    productFubini μ ν f =ᵐ[μ] fibreSection ν f :=
  ae_productCurry f

/-- Almost every fibre of the equivalence is represented by the original slice. -/
theorem ae_productFubini_coe (f : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, ⇑(productFubini μ ν f x) =ᵐ[ν] fun y => f (x, y) := by
  filter_upwards [ae_productFubini f, ae_fibreSection_coe (Lp.memLp f)] with x hx hcoe
  rwa [hx]

end Product

/-- Multiply an ordinary L² class by a measurable indicator. -/
def indicatorL2 {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {m : Measure A} {S : Set A} (hS : MeasurableSet S) (f : Lp E 2 m) : Lp E 2 m :=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f)

theorem indicatorL2_ae {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {m : Measure A} {S : Set A} (hS : MeasurableSet S) (f : Lp E 2 m) :
    indicatorL2 hS f =ᵐ[m] S.indicator f :=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp

/-- A product cut that depends only on the base becomes the same indicator
on the Hilbert-valued coefficient. -/
theorem productFubini_indicator [SFinite ν] [IsSeparable ν]
    {S : Set X} (hS : MeasurableSet S) (f : Lp ℂ 2 (μ.prod ν)) :
    productFubini μ ν (indicatorL2 (measurable_fst hS) f) =
      indicatorL2 hS (productFubini μ ν f) := by
  let g := indicatorL2 (measurable_fst hS) f
  change productFubini μ ν g = indicatorL2 hS (productFubini μ ν f)
  have hg : g =ᵐ[μ.prod ν] (Prod.fst ⁻¹' S).indicator f :=
    indicatorL2_ae (measurable_fst hS) f
  apply Lp.ext
  filter_upwards [ae_productFubini_coe g, ae_productFubini_coe f,
    Measure.ae_ae_eq_curry_of_prod hg, indicatorL2_ae hS (productFubini μ ν f)]
    with x hgc hfc hcut hout
  rw [hout]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    apply Lp.ext
    filter_upwards [hgc, hfc, hcut] with y h₁ h₂ h₃
    change g (x, y) = (Prod.fst ⁻¹' S).indicator f (x, y) at h₃
    rw [h₁, h₂, h₃, indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' S from hx)]
  · rw [indicator_of_notMem hx]
    apply Lp.ext
    filter_upwards [hgc, hcut, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := ν)] with y h₁ h₂ h₃
    change g (x, y) = (Prod.fst ⁻¹' S).indicator f (x, y) at h₂
    rw [h₁, h₂, indicator_of_notMem (show (x, y) ∉ Prod.fst ⁻¹' S from hx), h₃, Pi.zero_apply]

open BindingSourceCoefficients (Cartesian Coefficients coefficients occupation
  occupationCoefficients momentumCut momentumCut_mem_occupation)

/-- The Hilbert space of centred free-leg coefficients at one total momentum. -/
abbrev Fibre (n : ℕ) := Lp ℂ 2 (volume : Measure (Shell n))

/-- The scalar Cartesian momentum-fibre equivalence, valid also for one particle. -/
def cartesianFubini (n : ℕ) :
    Lp ℂ 2 (volume : Measure (Cartesian n)) ≃ₗᵢ[ℂ] Lp (Fibre n) 2 (volume : Measure Space3) := by
  letI : IsSeparable (volume : Measure (Shell n)) := isSeparable_of_sigmaFinite _
  exact productFubini (volume : Measure Space3) (volume : Measure (Shell n))

/-- The literal almost-everywhere section formula in physical momentum. -/
theorem ae_cartesianFubini (n : ℕ) (f : Lp ℂ 2 (volume : Measure (Cartesian n))) :
    ∀ᵐ p ∂(volume : Measure Space3), ⇑(cartesianFubini n f p) =ᵐ[volume] fun q => f (p, q) := by
  let : IsSeparable (volume : Measure (Shell n)) := isSeparable_of_sigmaFinite _
  exact ae_productFubini_coe f

theorem cartesianFubini_indicator (n : ℕ) {S : Set Space3} (hS : MeasurableSet S)
    (f : Lp ℂ 2 (volume : Measure (Cartesian n))) :
    cartesianFubini n (indicatorL2 (measurable_fst hS) f) = indicatorL2 hS (cartesianFubini n f) := by
  let : IsSeparable (volume : Measure (Shell n)) := isSeparable_of_sigmaFinite _
  exact productFubini_indicator hS f

/-- The ordinary Hilbert sum of curried coefficients over the finite spins. -/
abbrev SpinFibres (n : ℕ) := lp (fun _ : Spins (n + 1) => Lp (Fibre n) 2 (volume : Measure Space3)) 2

private def finiteLpLinearEquiv {I E G : Type*} [Finite I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : E ≃ₗᵢ[ℂ] G) : lp (fun _ : I => E) 2 ≃ₗ[ℂ] lp (fun _ : I => G) 2 where
  toFun f := ⟨fun i => T (f i), Memℓp.all _⟩
  invFun g := ⟨fun i => T.symm (g i), Memℓp.all _⟩
  left_inv f := lp.ext (funext fun i => T.symm_apply_apply (f i))
  right_inv g := lp.ext (funext fun i => T.apply_symm_apply (g i))
  map_add' f g := lp.ext (funext fun i => T.map_add (f i) (g i))
  map_smul' b f := lp.ext (funext fun i => T.map_smul b (f i))

private def finiteLpEquiv {I E G : Type*} [Finite I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : E ≃ₗᵢ[ℂ] G) : lp (fun _ : I => E) 2 ≃ₗᵢ[ℂ] lp (fun _ : I => G) 2 where
  toLinearEquiv := finiteLpLinearEquiv T
  norm_map' f := by
    let g := finiteLpLinearEquiv T f
    change ‖g‖ = ‖f‖
    have h₂ : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum : (∑' i, ‖g i‖ ^ (2 : ℝ≥0∞).toReal) = ∑' i, ‖f i‖ ^ (2 : ℝ≥0∞).toReal := by
      apply tsum_congr
      intro i
      change ‖T (f i)‖ ^ (2 : ℝ≥0∞).toReal = _
      rw [T.norm_map]
    have heq := (lp.norm_rpow_eq_tsum h₂ g).trans (hsum.trans (lp.norm_rpow_eq_tsum h₂ f).symm)
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using heq

/-- Curry every physical Cartesian spin component without changing its norm. -/
def spinFubini (n : ℕ) : Coefficients n ≃ₗᵢ[ℂ] SpinFibres n :=
  finiteLpEquiv (cartesianFubini n)

theorem spinFubini_apply (n : ℕ) (f : Coefficients n) (σ : Spins (n + 1)) :
    spinFubini n f σ = cartesianFubini n (f σ) := rfl

variable {H : Hilbert} {c : Constants} (F : Fock H c.hbar)

/-- The actual positive-particle Fock sector in the curried Cartesian coordinates. -/
def occupationFubini (n : ℕ) : occupation F n →ₗᵢ[ℂ] SpinFibres n :=
  (spinFubini n).toLinearIsometry.comp (occupationCoefficients F n)

/-- On the actual Fock occupation, the physical momentum cut is exactly the
base indicator on every curried spin component. -/
theorem occupationFubini_momentumCut (n : ℕ) (v : occupation F n) {S : Set Space3}
    (hS : MeasurableSet S) (σ : Spins (n + 1)) :
    occupationFubini F n ⟨momentumCut F S (v : H.E), momentumCut_mem_occupation F v.property hS⟩ σ =
      indicatorL2 hS (occupationFubini F n v σ) := by
  change cartesianFubini n (coefficients F n (momentumCut F S (v : H.E)) σ) =
    indicatorL2 hS (cartesianFubini n (coefficients F n (v : H.E) σ))
  have h := BindingSourceCoefficients.coefficients_momentumCut F n (v : H.E) hS
  have he := congrArg (fun f : Coefficients n => cartesianFubini n (f σ)) h
  exact he.trans (cartesianFubini_indicator n hS (coefficients F n (v : H.E) σ))

/-- The curried occupation coefficient is the normalized physical Fock wave
on almost every total-momentum fibre, simultaneously in all spin labels. -/
theorem ae_occupationFubini (n : ℕ) (v : occupation F n) :
    ∀ᵐ p ∂(volume : Measure Space3), ∀ᵐ q ∂(volume : Measure (Shell n)), ∀ σ,
      occupationFubini F n v σ p q =
        (BindingSourceCoefficients.normalization c : ℂ) *
          F.wave (n + 1) (v : H.E) (BindingSourceCoefficients.shell c n (p, q)) σ := by
  have hs (σ : Spins (n + 1)) :
      ∀ᵐ p ∂(volume : Measure Space3), ∀ᵐ q ∂(volume : Measure (Shell n)),
        occupationFubini F n v σ p q =
          (BindingSourceCoefficients.normalization c : ℂ) *
            F.wave (n + 1) (v : H.E) (BindingSourceCoefficients.shell c n (p, q)) σ := by
    let f := coefficients F n (v : H.E) σ
    let g (z : Cartesian n) := (BindingSourceCoefficients.normalization c : ℂ) *
      F.wave (n + 1) (v : H.E) (BindingSourceCoefficients.shell c n z) σ
    have hfg : f =ᵐ[(volume : Measure Space3).prod (volume : Measure (Shell n))] g :=
      (BindingSourceCoefficients.coefficients_ae F n (v : H.E)).mono fun z hz => hz σ
    change ∀ᵐ p ∂(volume : Measure Space3), ∀ᵐ q ∂(volume : Measure (Shell n)),
      cartesianFubini n f p q = g (p, q)
    filter_upwards [ae_cartesianFubini n f, Measure.ae_ae_eq_curry_of_prod hfg] with p hcur hrep
    exact hcur.trans hrep
  filter_upwards [ae_all_iff.mpr hs] with p hp
  exact ae_all_iff.mpr hp

end QG.Scalar.Binding.BindingSourceFubini
