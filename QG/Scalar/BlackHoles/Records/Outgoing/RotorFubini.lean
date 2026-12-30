import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Hilbert-valued version of the product-curried L² chart in
QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Records.RotorFubini

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

variable {V : Type*} [NormedAddCommGroup V]
  [CompleteSpace V] [TopologicalSpace.SeparableSpace V]

local instance targetMeasurableSpace : MeasurableSpace V := borel V
local instance targetBorelSpace : BorelSpace V := ⟨rfl⟩

local instance fibreMeasurableSpace : MeasurableSpace (Lp V 2 ν) := borel _
local instance fibreBorelSpace : BorelSpace (Lp V 2 ν) := ⟨rfl⟩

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

/-- The Hilbert-valued section, with value zero on the exceptional set where it is outside L². -/
def fibreSection (ν : Measure Y) (f : X × Y → V) (x : X) : (Lp V 2 ν) :=
  if h : MemLp (fun y => f (x, y)) 2 ν then h.toLp _ else 0

omit [MeasurableSpace X] [CompleteSpace V] [TopologicalSpace.SeparableSpace V] in
theorem fibreSection_of_memLp {f : X × Y → V} {x : X}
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

private theorem measurable_fibreSection [SFinite ν] [IsSeparable ν] {f : X × Y → V} (hf : Measurable f) :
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

omit [CompleteSpace V] [TopologicalSpace.SeparableSpace V] in
theorem ae_memLp_fibreSection {f : X × Y → V} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
  let K (x : X) := ∫⁻ y : Y, ‖f (x, y)‖ₑ ^ (2 : ℕ) ∂ν
  have hm : AEMeasurable K μ :=
    ((hf.aestronglyMeasurable.aemeasurable.enorm.pow_const _).lintegral_prod_right')
  have hfin : (∫⁻ x, K x ∂μ) < ∞ := by
    rw [← lintegral_prod _ (hf.aestronglyMeasurable.aemeasurable.enorm.pow_const _)]
    exact (memLp_two_iff hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, ae_lt_top' hm hfin.ne] with x hs hk
  exact (memLp_two_iff hs).mpr hk

omit [CompleteSpace V] [TopologicalSpace.SeparableSpace V] in
theorem ae_fibreSection_coe {f : X × Y → V} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, ⇑(fibreSection ν f x) =ᵐ[ν] fun y => f (x, y) := by
  filter_upwards [ae_memLp_fibreSection hf] with x hx
  rw [fibreSection_of_memLp hx]
  exact hx.coeFn_toLp

omit [CompleteSpace V] [TopologicalSpace.SeparableSpace V] in
theorem fibreSection_congr {f g : X × Y → V} (hf : MemLp f 2 (μ.prod ν))
    (hg : MemLp g 2 (μ.prod ν)) (h : f =ᵐ[μ.prod ν] g) :
    fibreSection ν f =ᵐ[μ] fibreSection ν g := by
  filter_upwards [ae_fibreSection_coe hf, ae_fibreSection_coe hg,
    Measure.ae_ae_eq_curry_of_prod h] with x hfx hgx hx
  exact Lp.ext ((hfx.trans hx).trans hgx.symm)

variable [IsSeparable ν]

private theorem memLp_fibreSection {f : X × Y → V} (hf : MemLp f 2 (μ.prod ν)) :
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

private theorem norm_fibreSection_toLp (f : Lp V 2 (μ.prod ν)) :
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

private def productCurry (f : Lp V 2 (μ.prod ν)) : Lp (Lp V 2 ν) 2 μ :=
  (memLp_fibreSection (Lp.memLp f)).toLp (fibreSection ν f)

private theorem ae_productCurry (f : Lp V 2 (μ.prod ν)) :
    productCurry f =ᵐ[μ] fibreSection ν f :=
  (memLp_fibreSection (Lp.memLp f)).coeFn_toLp

variable [NormedSpace ℂ V]

private def productCurryₗᵢ : Lp V 2 (μ.prod ν) →ₗᵢ[ℂ] Lp (Lp V 2 ν) 2 μ where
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
    (hs : MeasurableSet s) (hμs : μ s < ∞) (c : (Lp V 2 ν)) :
    indicatorConstLp 2 hs hμs.ne c ∈ range (productCurryₗᵢ (V := V) (μ := μ) (ν := ν)) := by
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
    filter_upwards [h₃, Lp.coeFn_zero (E := V) (p := 2) (μ := ν)] with y hy hz
    exact hy.trans ((indicator_of_notMem (show (x, y) ∉ Prod.fst ⁻¹' s from hx) _).trans hz.symm)

private theorem productCurry_surjective : Function.Surjective (productCurryₗᵢ (V := V) (μ := μ) (ν := ν)) := by
  have hClosed : IsClosed (range (productCurryₗᵢ (V := V) (μ := μ) (ν := ν))) :=
    productCurryₗᵢ.isometry.antilipschitzWith.isClosed_range productCurryₗᵢ.isometry.uniformContinuous
  refine fun g => Lp.induction (p := 2) ENNReal.ofNat_ne_top
    (fun u => u ∈ range (productCurryₗᵢ (V := V) (μ := μ) (ν := ν))) ?_ ?_ hClosed g
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact indicatorConstLp_mem_range_productCurry hs hμs c
  · rintro f g hf hg _ ⟨u, hu⟩ ⟨v, hv⟩
    rw [← hu, ← hv]
    exact ⟨u + v, map_add _ _ _⟩

/-- The unitary curried representation of product L² over a separable fibre measure. -/
def productFubini (μ : Measure X) (ν : Measure Y) [SFinite ν] [IsSeparable ν] :
    Lp V 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp (Lp V 2 ν) 2 μ :=
  LinearIsometryEquiv.ofSurjective (productCurryₗᵢ (V := V) (μ := μ) (ν := ν)) productCurry_surjective

theorem ae_productFubini (f : Lp V 2 (μ.prod ν)) :
    productFubini μ ν f =ᵐ[μ] fibreSection ν f :=
  ae_productCurry f

/-- Almost every fibre of the equivalence is represented by the original slice. -/
theorem ae_productFubini_coe (f : Lp V 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, ⇑(productFubini μ ν f x) =ᵐ[ν] fun y => f (x, y) := by
  filter_upwards [ae_productFubini f, ae_fibreSection_coe (Lp.memLp f)] with x hx hcoe
  rwa [hx]

end Product

end QG.Scalar.Records.RotorFubini
