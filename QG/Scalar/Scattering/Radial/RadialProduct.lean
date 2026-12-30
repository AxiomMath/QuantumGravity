import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Currying and pointwise operator action on a product with real Lebesgue measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Scattering

abbrev RadialScalarL2 := Lp ℂ 2 (volume : Measure ℝ)

local instance radialScalarSecondCountableTopology : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.isEmbedding.secondCountableTopology

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

local instance : MeasurableSpace RadialScalarL2 := borel _
local instance : BorelSpace RadialScalarL2 := ⟨rfl⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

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
def radialSection (f : X × ℝ → ℂ) (x : X) : RadialScalarL2 :=
  if h : MemLp (fun y => f (x, y)) 2 volume then h.toLp _ else 0

omit [MeasurableSpace X] in
theorem radialSection_of_memLp {f : X × ℝ → ℂ} {x : X}
    (h : MemLp (fun y => f (x, y)) 2 volume) :
    radialSection f x = h.toLp _ := dite_eq_left h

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

private theorem measurable_radialSection {f : X × ℝ → ℂ} (hf : Measurable f) :
    Measurable (radialSection f) := by
  have hslice (x : X) : Measurable (fun y => f (x, y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hmem : MeasurableSet {x | MemLp (fun y => f (x, y)) 2 volume} := by
    simp_rw [memLp_two_iff (hslice _).aestronglyMeasurable]
    exact measurableSet_lt ((hf.enorm.pow_const _).lintegral_prod_right') measurable_const
  refine measurable_of_dist_right fun g => ?_
  let d (z : X × ℝ) := f z - g z.2
  have hd : Measurable d := hf.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  let H (x : X) := ∫⁻ y : ℝ, ‖d (x, y)‖ₑ ^ (2 : ℕ)
  have hH : Measurable H := (hd.enorm.pow_const _).lintegral_prod_right'
  have hm : Measurable (fun x => ((H x) ^ ((2 : ℝ)⁻¹)).toReal) :=
    (hH.pow_const _).ennreal_toReal
  have heq : (fun x => dist (radialSection f x) g) =
      {x | MemLp (fun y => f (x, y)) 2 volume}.piecewise
        (fun x => ((H x) ^ ((2 : ℝ)⁻¹)).toReal) (fun _ => dist 0 g) := by
    funext x
    by_cases hx : MemLp (fun y => f (x, y)) 2 volume
    · have hx' : x ∈ {x | MemLp (fun y => f (x, y)) 2 volume} := hx
      rw [piecewise_eq_of_mem _ _ _ hx', radialSection_of_memLp hx, Lp.dist_def]
      have hdist : eLpNorm (⇑(hx.toLp fun y => f (x, y)) - ⇑g) 2 volume =
          eLpNorm (fun y => d (x, y)) 2 volume :=
        eLpNorm_congr_ae (hx.coeFn_toLp.sub ae_eq_rfl)
      have hdx : AEStronglyMeasurable (fun y => d (x, y)) volume :=
        (hd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [hdist, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top hdx]
      simp only [H, ENNReal.toReal_ofNat, ennreal_rpow_two, one_div]
    · have hx' : x ∉ {x | MemLp (fun y => f (x, y)) 2 volume} := hx
      rw [piecewise_eq_of_notMem _ _ _ hx']
      simp [radialSection, hx]
  rw [heq]
  exact hm.piecewise hmem measurable_const

section Product

theorem ae_memLp_radialSection {f : X × ℝ → ℂ} (hf : MemLp f 2 (μ.prod (volume : Measure ℝ))) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 volume := by
  let K (x : X) := ∫⁻ y : ℝ, ‖f (x, y)‖ₑ ^ (2 : ℕ)
  have hm : AEMeasurable K μ :=
    ((hf.aestronglyMeasurable.aemeasurable.enorm.pow_const _).lintegral_prod_right')
  have hfin : (∫⁻ x, K x ∂μ) < ∞ := by
    rw [← lintegral_prod _ (hf.aestronglyMeasurable.aemeasurable.enorm.pow_const _)]
    exact (memLp_two_iff hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, ae_lt_top' hm hfin.ne] with x hs hk
  exact (memLp_two_iff hs).mpr hk

theorem ae_radialSection_coe {f : X × ℝ → ℂ} (hf : MemLp f 2 (μ.prod (volume : Measure ℝ))) :
    ∀ᵐ x ∂μ, ⇑(radialSection f x) =ᵐ[volume] fun y => f (x, y) := by
  filter_upwards [ae_memLp_radialSection hf] with x hx
  rw [radialSection_of_memLp hx]
  exact hx.coeFn_toLp

theorem radialSection_congr {f g : X × ℝ → ℂ} (hf : MemLp f 2 (μ.prod (volume : Measure ℝ)))
    (hg : MemLp g 2 (μ.prod (volume : Measure ℝ))) (h : f =ᵐ[μ.prod (volume : Measure ℝ)] g) :
    radialSection f =ᵐ[μ] radialSection g := by
  filter_upwards [ae_radialSection_coe hf, ae_radialSection_coe hg,
    Measure.ae_ae_eq_curry_of_prod h] with x hfx hgx hx
  exact Lp.ext ((hfx.trans hx).trans hgx.symm)

private theorem memLp_radialSection {f : X × ℝ → ℂ} (hf : MemLp f 2 (μ.prod (volume : Measure ℝ))) :
    MemLp (radialSection f) 2 μ := by
  have hrep : MemLp hf.aestronglyMeasurable.mk 2 (μ.prod (volume : Measure ℝ)) :=
    hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk
  have hm : AEStronglyMeasurable (radialSection f) μ :=
    AEStronglyMeasurable.congr
      ((measurable_radialSection hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable).aestronglyMeasurable)
      (radialSection_congr hf hrep hf.aestronglyMeasurable.ae_eq_mk).symm
  apply (memLp_two_iff hm).mpr
  calc
    _ = ∫⁻ x, ∫⁻ y : ℝ, ‖f (x, y)‖ₑ ^ (2 : ℕ) ∂volume ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_memLp_radialSection hf] with x hx
      rw [radialSection_of_memLp hx, Lp.enorm_toLp, eLpNorm_two_pow hx.aestronglyMeasurable]
    _ = ∫⁻ z : X × ℝ, ‖f z‖ₑ ^ (2 : ℕ) ∂μ.prod (volume : Measure ℝ) :=
      (lintegral_prod _ (hf.aestronglyMeasurable.aemeasurable.enorm.pow_const _)).symm
    _ < ∞ := (memLp_two_iff hf.aestronglyMeasurable).mp hf

private theorem norm_radialSection_toLp (f : Lp ℂ 2 (μ.prod (volume : Measure ℝ))) :
    ‖(memLp_radialSection (Lp.memLp f)).toLp (radialSection f)‖ = ‖f‖ := by
  let H := (memLp_radialSection (Lp.memLp f)).toLp (radialSection f)
  have heq : ‖H‖ₑ ^ (2 : ℕ) = ‖f‖ₑ ^ (2 : ℕ) := by
    rw [Lp.enorm_toLp, eLpNorm_two_pow (memLp_radialSection (Lp.memLp f)).aestronglyMeasurable,
      Lp.enorm_def f, eLpNorm_two_pow (Lp.aestronglyMeasurable f),
      lintegral_prod _ ((Lp.aestronglyMeasurable f).aemeasurable.enorm.pow_const _)]
    apply lintegral_congr_ae
    filter_upwards [ae_memLp_radialSection (Lp.memLp f)] with x hx
    rw [radialSection_of_memLp hx, Lp.enorm_toLp, eLpNorm_two_pow hx.aestronglyMeasurable]
  have hs := congrArg ENNReal.toReal heq
  simp only [ENNReal.toReal_pow, toReal_enorm] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

private def radialCurry (f : Lp ℂ 2 (μ.prod (volume : Measure ℝ))) : Lp RadialScalarL2 2 μ :=
  (memLp_radialSection (Lp.memLp f)).toLp (radialSection f)

private theorem ae_radialCurry (f : Lp ℂ 2 (μ.prod (volume : Measure ℝ))) :
    radialCurry f =ᵐ[μ] radialSection f :=
  (memLp_radialSection (Lp.memLp f)).coeFn_toLp

private def radialCurryₗᵢ : Lp ℂ 2 (μ.prod (volume : Measure ℝ)) →ₗᵢ[ℂ] Lp RadialScalarL2 2 μ where
  toFun := radialCurry
  map_add' f g := by
    apply Lp.ext
    filter_upwards [ae_radialCurry (f + g), ae_radialCurry f, ae_radialCurry g,
      Lp.coeFn_add (radialCurry f) (radialCurry g),
      ae_radialSection_coe (Lp.memLp (f + g)), ae_radialSection_coe (Lp.memLp f),
      ae_radialSection_coe (Lp.memLp g), Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_add f g)]
      with x hfg hf hg hadd hsfg hsf hsg hsadd
    change radialCurry (f + g) x = (radialCurry f + radialCurry g) x
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    apply Lp.ext
    filter_upwards [hsfg, hsf, hsg, hsadd, Lp.coeFn_add (radialSection f x) (radialSection g x)]
      with y h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, h₃, h₅, Pi.add_apply]
    exact h₄
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [ae_radialCurry (c • f), ae_radialCurry f, Lp.coeFn_smul c (radialCurry f),
      ae_radialSection_coe (Lp.memLp (c • f)), ae_radialSection_coe (Lp.memLp f),
      Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_smul c f)]
      with x hcf hf hsmul hscf hsf hssmul
    change radialCurry (c • f) x = (c • radialCurry f) x
    rw [hcf, hsmul, Pi.smul_apply, hf]
    apply Lp.ext
    filter_upwards [hscf, hsf, hssmul, Lp.coeFn_smul c (radialSection f x)]
      with y h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₄, Pi.smul_apply]
    exact h₃
  norm_map' := norm_radialSection_toLp

private theorem indicatorConstLp_mem_range_radialCurry {s : Set X}
    (hs : MeasurableSet s) (hμs : μ s < ∞) (c : RadialScalarL2) :
    indicatorConstLp 2 hs hμs.ne c ∈ range (radialCurryₗᵢ (μ := μ)) := by
  let F (z : X × ℝ) := (Prod.fst ⁻¹' s).indicator (fun w : X × ℝ => c w.2) z
  have hF : Measurable F :=
    ((Lp.stronglyMeasurable c).measurable.comp measurable_snd).indicator
      (measurable_fst hs)
  have hSlice (x : X) :
      (∫⁻ y : ℝ, ‖F (x, y)‖ₑ ^ (2 : ℕ)) =
        s.indicator (fun _ => ‖c‖ₑ ^ (2 : ℕ)) x := by
    by_cases hx : x ∈ s
    · have hFx (y : ℝ) : F (x, y) = c y := indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' s from hx) _
      simp_rw [hFx, indicator_of_mem hx, ← eLpNorm_two_pow (Lp.aestronglyMeasurable c), Lp.enorm_def]
    · have hFx (y : ℝ) : F (x, y) = 0 := indicator_of_notMem (show (x, y) ∉ Prod.fst ⁻¹' s from hx) _
      simp [hFx, indicator_of_notMem hx]
  have hf : MemLp F 2 (μ.prod (volume : Measure ℝ)) := by
    apply (memLp_two_iff hF.aestronglyMeasurable).mpr
    rw [lintegral_prod _ ((hF.enorm.pow_const _).aemeasurable)]
    simp_rw [hSlice]
    rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (enorm_lt_top (x := c))) hμs
  refine ⟨hf.toLp F, ?_⟩
  change radialCurry (hf.toLp F) = _
  apply Lp.ext
  filter_upwards [ae_radialCurry (hf.toLp F),
    radialSection_congr (Lp.memLp (hf.toLp F)) hf hf.coeFn_toLp, ae_radialSection_coe hf,
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c)]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₄]
  apply Lp.ext
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    filter_upwards [h₃] with y hy
    exact hy.trans (indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' s from hx) _)
  · rw [indicator_of_notMem hx]
    filter_upwards [h₃, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with y hy hz
    exact hy.trans ((indicator_of_notMem (show (x, y) ∉ Prod.fst ⁻¹' s from hx) _).trans hz.symm)

private theorem radialCurry_surjective : Function.Surjective (radialCurryₗᵢ (μ := μ)) := by
  have hClosed : IsClosed (range (radialCurryₗᵢ (μ := μ))) :=
    radialCurryₗᵢ.isometry.antilipschitzWith.isClosed_range radialCurryₗᵢ.isometry.uniformContinuous
  refine fun g => Lp.induction (p := 2) ENNReal.ofNat_ne_top
    (fun u => u ∈ range (radialCurryₗᵢ (μ := μ))) ?_ ?_ hClosed g
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact indicatorConstLp_mem_range_radialCurry hs hμs c
  · rintro f g hf hg _ ⟨u, hu⟩ ⟨v, hv⟩
    rw [← hu, ← hv]
    exact ⟨u + v, map_add _ _ _⟩

/-- The linear isometry from product L² to L² of scalar fibres. -/
def radialFubini (μ : Measure X) :
    Lp ℂ 2 (μ.prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ] Lp RadialScalarL2 2 μ :=
  LinearIsometryEquiv.ofSurjective radialCurryₗᵢ radialCurry_surjective

theorem ae_radialFubini (f : Lp ℂ 2 (μ.prod (volume : Measure ℝ))) :
    radialFubini μ f =ᵐ[μ] radialSection f :=
  ae_radialCurry f

/-- Act by the same bounded operator on almost every scalar radial fibre. -/
def radialProductOperator (μ : Measure X)
    (T : RadialScalarL2 →L[ℂ] RadialScalarL2) : Lp ℂ 2 (μ.prod (volume : Measure ℝ)) →L[ℂ] Lp ℂ 2 (μ.prod (volume : Measure ℝ)) :=
  (radialFubini μ).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((T.compLpL 2 μ).comp (radialFubini μ).toLinearIsometry.toContinuousLinearMap)

theorem norm_radialProductOperator_le (T : RadialScalarL2 →L[ℂ] RadialScalarL2) :
    ‖radialProductOperator μ T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  change ‖(radialFubini μ).symm (T.compLpL 2 μ (radialFubini μ f))‖ ≤ ‖T‖ * ‖f‖
  rw [(radialFubini μ).symm.norm_map, ← (radialFubini μ).norm_map f]
  exact ((T.compLpL 2 μ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (T.norm_compLpL_le (p := 2) (μ := μ)) (norm_nonneg _))

theorem ae_radialProductOperator_section (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    (f : Lp ℂ 2 (μ.prod (volume : Measure ℝ))) :
    ∀ᵐ x ∂μ, radialSection (radialProductOperator μ T f) x = T (radialSection f x) := by
  have h : radialFubini μ (radialProductOperator μ T f) = T.compLpL 2 μ (radialFubini μ f) :=
    (radialFubini μ).apply_symm_apply _
  filter_upwards [ae_radialFubini (radialProductOperator μ T f), ae_radialFubini f,
    T.coeFn_compLpL (p := 2) (μ := μ) (radialFubini μ f)] with x ho hi hx
  rw [← ho, ← hi, h]
  exact hx

/-- Almost every raw input and output section lies in L², and the induced
classes are related by the scalar operator. -/
theorem ae_radialProductOperator_toLp (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    (f : Lp ℂ 2 (μ.prod (volume : Measure ℝ))) :
    ∀ᵐ x ∂μ, ∃ hOut : MemLp (fun y => radialProductOperator μ T f (x, y)) 2 volume,
      ∃ hIn : MemLp (fun y => f (x, y)) 2 volume,
        hOut.toLp _ = T (hIn.toLp _) := by
  filter_upwards [ae_memLp_radialSection (Lp.memLp (radialProductOperator μ T f)),
    ae_memLp_radialSection (Lp.memLp f), ae_radialProductOperator_section T f]
    with x hOut hIn h
  exact ⟨hOut, hIn, by simpa only [radialSection_of_memLp hOut, radialSection_of_memLp hIn] using h⟩

end Product

end QG.Scalar.Scattering
