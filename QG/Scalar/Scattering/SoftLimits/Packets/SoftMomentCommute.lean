import QG.Scalar.Scattering.Radial.RadialProductFree
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPhase
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private theorem moment_memLp_section {X Y E : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] {u : X × Y → E} (hu : MemLp u 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => u (x, y)) 2 ν := by
  have hs := hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  filter_upwards [hu.aestronglyMeasurable.prodMk_left, hs.prod_right_ae] with x hx hi
  exact (memLp_two_iff_integrable_sq_norm hx).mpr hi

private theorem moment_memLp_average {X Y E : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [IsFiniteMeasure ν]
    {u : X × Y → E} (hu : MemLp u 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, u (x, y) ∂ν) 2 μ := by
  have hs := hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hm := hu.aestronglyMeasurable.integral_prod_right'
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  refine (hs.integral_prod_left.const_mul (ν.real univ)).mono' (hm.norm.pow 2) ?_
  filter_upwards [moment_memLp_section hu] with x hx
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hOne : MemLp (fun _ : Y => (1 : ℝ)) 2 ν := memLp_const _
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun _ : Y => (1 : ℝ)) (g := fun y => ‖u (x, y)‖)
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => norm_nonneg _)
    (htwo.symm ▸ hOne) (htwo.symm ▸ hx.norm)
  have hBound : ‖∫ y, u (x, y) ∂ν‖ ≤
      Real.sqrt (ν.real univ) * Real.sqrt (∫ y, ‖u (x, y)‖ ^ 2 ∂ν) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [one_mul, Real.sqrt_eq_rpow, Real.rpow_two, one_pow, integral_const,
      smul_eq_mul, mul_one] using hHolder
  have hSquared := pow_le_pow_left₀ (norm_nonneg _) hBound 2
  rw [mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hSquared
  simpa only [Real.norm_of_nonneg (sq_nonneg _), Pi.mul_apply] using hSquared

private theorem moment_weighted_memLp {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure X} {u : X → E} (hu : MemLp u 2 μ)
    {a : X → ℂ} (ha : Measurable a) {C : ℝ} (hb : ∀ x, ‖a x‖ ≤ C) :
    MemLp (fun x => a x • u x) 2 μ :=
  hu.of_le_mul (ha.aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (ae_of_all _ fun x => (norm_smul_le (a x) (u x)).trans
      (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)))

private theorem moment_indicator_inner {s : Set ℝ} (hs : MeasurableSet s)
    (hfin : (volume : Measure ℝ) s < ∞) (b : RadialScalarL2) :
    ⟪indicatorConstLp 2 hs hfin.ne (1 : ℂ), b⟫_ℂ = ∫ y in s, b y := by
  rw [L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hfin.ne)
    (c := (1 : ℂ))] with y hy
  rw [hy]
  by_cases hys : y ∈ s
  · simp [indicator_of_mem hys, RCLike.inner_apply]
  · simp [indicator_of_notMem hys, RCLike.inner_apply]

private theorem moment_coe_integral {F : Angle × ℝ → ℂ}
    (hF : MemLp F 2 (phaseTwo.prod (volume : Measure ℝ)))
    {U : Angle → RadialScalarL2} (hU : Integrable U phaseTwo)
    (hcoe : ∀ᵐ θ ∂phaseTwo, ∀ᵐ y ∂(volume : Measure ℝ), U θ y = F (θ, y)) :
    ∀ᵐ y ∂(volume : Measure ℝ), (∫ θ, U θ ∂phaseTwo : RadialScalarL2) y =
      ∫ θ, F (θ, y) ∂phaseTwo := by
  have hlocal (s : Set ℝ) (hfin : (volume : Measure ℝ) s < ∞) :
      Integrable F (phaseTwo.prod ((volume : Measure ℝ).restrict s)) := by
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict s) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact (hF.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integrable
      (by norm_num)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hfin
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict s) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ((Lp.memLp (∫ θ, U θ ∂phaseTwo : RadialScalarL2)).mono_measure
      Measure.restrict_le_self).integrable (by norm_num)
  · intro s hs hfin
    exact (hlocal s hfin).integral_prod_right
  · intro s hs hfin
    let S : RadialScalarL2 := indicatorConstLp 2 hs hfin.ne (1 : ℂ)
    calc
      (∫ y in s, (∫ θ, U θ ∂phaseTwo : RadialScalarL2) y) =
          ⟪S, ∫ θ, U θ ∂phaseTwo⟫_ℂ := (moment_indicator_inner hs hfin _).symm
      _ = ∫ θ, ⟪S, U θ⟫_ℂ ∂phaseTwo := (integral_inner hU S).symm
      _ = ∫ θ, (∫ y in s, F (θ, y) ∂(volume : Measure ℝ)) ∂phaseTwo := by
        apply integral_congr_ae
        filter_upwards [hcoe] with θ hθ
        rw [moment_indicator_inner hs hfin]
        exact integral_congr_ae (ae_mono Measure.restrict_le_self hθ)
      _ = ∫ y in s, ∫ θ, F (θ, y) ∂phaseTwo :=
        integral_integral_swap (f := fun θ y => F (θ, y)) (hlocal s hfin)

private abbrev momentumMeasure : Measure Space3 := volume

private theorem moment_average_spec (f : RadialProductL2 (momentumMeasure.prod phaseTwo))
    {g : Angle → ℂ} (hg : Measurable g) {C : ℝ} (hb : ∀ θ, ‖g θ‖ ≤ C) :
    (∀ᵐ v ∂momentumMeasure, Integrable (fun θ => g θ • radialSection f (v, θ)) phaseTwo) ∧
    ∃ G : RadialProductL2 momentumMeasure,
      (∀ᵐ v ∂momentumMeasure, radialSection G v =
        ∫ θ, g θ • radialSection f (v, θ) ∂phaseTwo) ∧
      ∀ᵐ z ∂momentumMeasure.prod (volume : Measure ℝ),
        G z = ∫ θ, g θ * f ((z.1, θ), z.2) ∂phaseTwo := by
  let U (p : Space3 × Angle) := g p.2 • radialFubini (momentumMeasure.prod phaseTwo) f p
  have hU : MemLp U 2 (momentumMeasure.prod phaseTwo) :=
    moment_weighted_memLp (Lp.memLp _) (hg.comp measurable_snd) (fun p => hb p.2)
  have hInt : ∀ᵐ v ∂momentumMeasure, Integrable (fun θ => U (v, θ)) phaseTwo :=
    (moment_memLp_section hU).mono fun _ h => h.integrable (by norm_num)
  have hEq : ∀ᵐ v ∂momentumMeasure, ∀ᵐ θ ∂phaseTwo, U (v, θ) =
      g θ • radialSection f (v, θ) := by
    refine Measure.ae_ae_of_ae_prod (p := fun p => U p = g p.2 • radialSection f p) ?_
    filter_upwards [ae_radialFubini f] with p hp
    exact congrArg (g p.2 • ·) hp
  refine ⟨?_, ?_⟩
  · filter_upwards [hEq, hInt] with v hv hi
    exact hi.congr hv
  let A (v : Space3) := ∫ θ, U (v, θ) ∂phaseTwo
  have hA : MemLp A 2 momentumMeasure := moment_memLp_average hU
  let G := (radialFubini momentumMeasure).symm (hA.toLp A)
  have hGA : ∀ᵐ v ∂momentumMeasure, radialSection G v = A v := by
    have h := ae_radialFubini G
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h.symm.trans hA.coeFn_toLp
  refine ⟨G, ?_, ?_⟩
  · filter_upwards [hGA, hEq] with v hv he
    exact hv.trans (integral_congr_ae he)
  let F (p : Space3 × Angle × ℝ) := g p.2.1 * f ((p.1, p.2.1), p.2.2)
  have hF : MemLp F 2 (momentumMeasure.prod (phaseTwo.prod (volume : Measure ℝ))) := by
    have hReassoc := (measurePreserving_prodAssoc momentumMeasure phaseTwo
      (volume : Measure ℝ)).symm MeasurableEquiv.prodAssoc
    exact moment_weighted_memLp ((Lp.memLp f).comp_measurePreserving hReassoc)
      (hg.comp (measurable_fst.comp measurable_snd)) (fun p => hb p.2.1)
  have hCoe : ∀ᵐ v ∂momentumMeasure, ∀ᵐ θ ∂phaseTwo,
      ∀ᵐ y ∂(volume : Measure ℝ), U (v, θ) y = F (v, θ, y) := by
    filter_upwards [hEq, Measure.ae_ae_of_ae_prod (ae_radialSection_coe (Lp.memLp f))]
      with v hv hf
    filter_upwards [hv, hf] with θ hθ hcoeff
    rw [hθ]
    filter_upwards [Lp.coeFn_smul (g θ) (radialSection f (v, θ)), hcoeff] with y hy hy'
    simp only [hy, Pi.smul_apply, smul_eq_mul, F, hy']
  have hMeas : Measurable (fun z : Space3 × ℝ =>
      ∫ θ, g θ * f ((z.1, θ), z.2) ∂phaseTwo) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    exact (hg.comp measurable_snd).mul ((Lp.stronglyMeasurable f).measurable.comp (by fun_prop))
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (Lp.stronglyMeasurable G).measurable hMeas)).mpr
  filter_upwards [hGA, ae_radialSection_coe (Lp.memLp G), hInt,
    moment_memLp_section hF, hCoe] with v hv hg' hi hf hc
  exact (hg'.symm.trans (by rw [hv])).trans (moment_coe_integral hf hi hc)

theorem softMoment_commute
    (ϑ : Canonical.LogMass.Cutoff)
    (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    (t : ℝ) (f : RadialProductL2 ((volume : Measure Space3).prod phaseTwo))
    {g : Angle → ℂ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ θ, ‖g θ‖ ≤ C) :
    ∃ G : RadialProductL2 (volume : Measure Space3),
      (∀ᵐ z ∂(volume : Measure Space3).prod (volume : Measure ℝ),
        G z = ∫ θ, g θ * f ((z.1, θ), z.2) ∂phaseTwo) ∧
      ∀ᵐ z ∂(volume : Measure Space3).prod (volume : Measure ℝ),
        productRadialConjugate ϑ measurable_id T t G z =
          ∫ θ, g θ * productRadialConjugate ϑ measurable_fst T t f
            ((z.1, θ), z.2) ∂phaseTwo := by
  obtain ⟨hInt, G, hG, hGcoe⟩ := moment_average_spec f hg hb
  let fT := productRadialConjugate ϑ measurable_fst T t f
  obtain ⟨_, GT, hGT, hGTcoe⟩ := moment_average_spec fT hg hb
  refine ⟨G, hGcoe, ?_⟩
  have hLift : productRadialConjugate ϑ measurable_id T t G = GT := by
    apply (radialFubini (volume : Measure Space3)).injective
    apply Lp.ext
    filter_upwards [ae_radialFubini (productRadialConjugate ϑ measurable_id T t G),
      ae_radialFubini GT, ae_productRadialConjugate_section ϑ measurable_id T t G,
      hInt, hG, hGT, Measure.ae_ae_of_ae_prod
        (ae_productRadialConjugate_section ϑ measurable_fst T t f)]
      with v hv hvt hCG hi hGv hGTv hfT
    rw [hv, hvt, hCG, hGv, hGTv]
    let L : RadialScalarL2 →L[ℂ] RadialScalarL2 :=
      (freeRadialPhase ϑ v (-t)).toContinuousLinearMap ∘L T ∘L
        (freeRadialPhase ϑ v t).toContinuousLinearMap
    change L (∫ θ, g θ • radialSection f (v, θ) ∂phaseTwo) =
      ∫ θ, g θ • radialSection fT (v, θ) ∂phaseTwo
    rw [← L.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards [hfT] with θ hθ
    rw [map_smul]
    exact congrArg (g θ • ·) hθ.symm
  rw [hLift]
  exact hGTcoe

end QG.Scalar.Scattering
