import QG.Scalar.Scattering.Radial.RadialProduct
import QG.Scalar.Scattering.Delay.StarCarrier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Product-space free conjugation with the exact log-mass energy. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

variable {X : Type*} [MeasurableSpace X]

abbrev RadialProductL2 (μ : Measure X) := Lp ℂ 2 (μ.prod (volume : Measure ℝ))

/-- The exact free phase on the spectator and log-mass product. -/
def productRadialPhaseFactor (ϑ : Cutoff) (v : X → Space3) (t : ℝ) (p : X × ℝ) : ℂ :=
  cis (-(t * (momentumAt ϑ (v p.1) p.2).1))

private theorem measurable_productRadialPhaseFactor (ϑ : Cutoff) {v : X → Space3}
    (hv : Measurable v) (t : ℝ) : Measurable (productRadialPhaseFactor ϑ v t) := by
  have hE : Measurable (fun p : X × ℝ => (momentumAt ϑ (v p.1) p.2).1) := by
    unfold momentumAt massAt
    fun_prop
  unfold productRadialPhaseFactor cis
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hE).neg))

omit [MeasurableSpace X] in
private theorem norm_productRadialPhaseFactor (ϑ : Cutoff) (v : X → Space3)
    (t : ℝ) (p : X × ℝ) : ‖productRadialPhaseFactor ϑ v t p‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem memLp_productRadialPhase {μ : Measure X} (ϑ : Cutoff) {v : X → Space3}
    (hv : Measurable v) (t : ℝ) (f : RadialProductL2 μ) :
    MemLp (fun p => productRadialPhaseFactor ϑ v t p * f p) 2 (μ.prod (volume : Measure ℝ)) := by
  refine (Lp.memLp f).congr_norm
    ((measurable_productRadialPhaseFactor ϑ hv t).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_productRadialPhaseFactor, one_mul]

/-- The exact free dispersion acts isometrically by multiplication on product L². -/
def productRadialPhase {μ : Measure X} (ϑ : Cutoff) {v : X → Space3}
    (hv : Measurable v) (t : ℝ) : RadialProductL2 μ →ₗᵢ[ℂ] RadialProductL2 μ where
  toFun f := (memLp_productRadialPhase ϑ hv t f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_productRadialPhase ϑ hv t (f + g)).coeFn_toLp, Lp.coeFn_add f g,
      (memLp_productRadialPhase ϑ hv t f).coeFn_toLp,
      (memLp_productRadialPhase ϑ hv t g).coeFn_toLp,
      Lp.coeFn_add ((memLp_productRadialPhase ϑ hv t f).toLp _)
        ((memLp_productRadialPhase ϑ hv t g).toLp _)] with p hfg hsum hf hg hs
    rw [hfg, hs, hsum]
    simp only [Pi.add_apply, hf, hg, mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(memLp_productRadialPhase ϑ hv t (a • f)).coeFn_toLp, Lp.coeFn_smul a f,
      (memLp_productRadialPhase ϑ hv t f).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_productRadialPhase ϑ hv t f).toLp _)] with p haf h₁ hf h₂
    simp only [RingHom.id_apply]
    rw [haf, h₁, h₂]
    simp only [Pi.smul_apply, hf, smul_eq_mul]
    ring
  norm_map' f := by
    change ‖(memLp_productRadialPhase ϑ hv t f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (memLp_productRadialPhase ϑ hv t f).aestronglyMeasurable
      (Lp.aestronglyMeasurable f)
    exact Eventually.of_forall fun p => by rw [norm_mul, norm_productRadialPhaseFactor, one_mul]

theorem productRadialPhase_ae {μ : Measure X} (ϑ : Cutoff) {v : X → Space3}
    (hv : Measurable v) (t : ℝ) (f : RadialProductL2 μ) :
    productRadialPhase ϑ hv t f =ᵐ[μ.prod (volume : Measure ℝ)]
      fun p => productRadialPhaseFactor ϑ v t p * f p :=
  (memLp_productRadialPhase ϑ hv t f).coeFn_toLp

theorem productRadialPhase_neg_apply {μ : Measure X} (ϑ : Cutoff) {v : X → Space3}
    (hv : Measurable v) (t : ℝ) (f : RadialProductL2 μ) :
    productRadialPhase ϑ hv (-t) (productRadialPhase ϑ hv t f) = f := by
  apply Lp.ext
  filter_upwards [productRadialPhase_ae ϑ hv (-t) (productRadialPhase ϑ hv t f),
    productRadialPhase_ae ϑ hv t f] with p h₁ h₂
  rw [h₁, h₂, ← mul_assoc]
  have hcancel :
      productRadialPhaseFactor ϑ v (-t) p * productRadialPhaseFactor ϑ v t p = 1 := by
    unfold productRadialPhaseFactor cis
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    simp
  rw [hcancel, one_mul]

/-- The global free multiplier, with inverse at negative time. -/
def productRadialPhaseUnitary {μ : Measure X} (ϑ : Cutoff) {v : X → Space3}
    (hv : Measurable v) (t : ℝ) : RadialProductL2 μ ≃ₗᵢ[ℂ] RadialProductL2 μ :=
  LinearIsometryEquiv.ofLinearIsometry (productRadialPhase ϑ hv t)
    (productRadialPhase ϑ hv (-t)).toLinearMap
    (LinearMap.ext fun f => by
      change productRadialPhase ϑ hv t (productRadialPhase ϑ hv (-t) f) = f
      simpa only [neg_neg] using productRadialPhase_neg_apply ϑ hv (-t) f)
    (LinearMap.ext fun f => productRadialPhase_neg_apply ϑ hv t f)

@[simp] theorem productRadialPhaseUnitary_apply {μ : Measure X} (ϑ : Cutoff) {v : X → Space3}
    (hv : Measurable v) (t : ℝ) (f : RadialProductL2 μ) :
    productRadialPhaseUnitary ϑ hv t f = productRadialPhase ϑ hv t f := rfl

@[simp] theorem productRadialPhaseUnitary_symm_apply {μ : Measure X} (ϑ : Cutoff)
    {v : X → Space3} (hv : Measurable v) (t : ℝ) (f : RadialProductL2 μ) :
    (productRadialPhaseUnitary ϑ hv t).symm f = productRadialPhase ϑ hv (-t) f := rfl

theorem ae_productRadialPhase_section {μ : Measure X} (ϑ : Cutoff) {v : X → Space3}
    (hv : Measurable v) (t : ℝ) (f : RadialProductL2 μ) :
    ∀ᵐ x ∂μ, radialSection (productRadialPhase ϑ hv t f) x =
      freeRadialPhase ϑ (v x) t (radialSection f x) := by
  filter_upwards [ae_radialSection_coe (Lp.memLp (productRadialPhase ϑ hv t f)),
    ae_radialSection_coe (Lp.memLp f),
    Measure.ae_ae_eq_curry_of_prod (productRadialPhase_ae ϑ hv t f)] with x ho hi hprod
  apply Lp.ext
  filter_upwards [ho, hi, hprod, freeRadialPhase_ae ϑ (v x) t (radialSection f x)]
    with y h₁ h₂ h₃ h₄
  rw [h₁, h₄, freeRadialColumn, h₂]
  exact h₃

/-- Conjugate the lifted radial operator by the exact global free dispersion. -/
def productRadialConjugate {μ : Measure X} (ϑ : Cutoff) {v : X → Space3}
    (hv : Measurable v) (T : RadialScalarL2 →L[ℂ] RadialScalarL2) (t : ℝ)
    (f : RadialProductL2 μ) : RadialProductL2 μ :=
  productRadialPhase ϑ hv (-t) (radialProductOperator μ T (productRadialPhase ϑ hv t f))

theorem ae_productRadialConjugate_section {μ : Measure X} (ϑ : Cutoff) {v : X → Space3}
    (hv : Measurable v) (T : RadialScalarL2 →L[ℂ] RadialScalarL2) (t : ℝ) (f : RadialProductL2 μ) :
    ∀ᵐ x ∂μ, radialSection (productRadialConjugate ϑ hv T t f) x =
      freeRadialPhase ϑ (v x) (-t) (T (freeRadialPhase ϑ (v x) t (radialSection f x))) := by
  filter_upwards [ae_productRadialPhase_section ϑ hv (-t)
      (radialProductOperator μ T (productRadialPhase ϑ hv t f)),
    ae_radialProductOperator_section T (productRadialPhase ϑ hv t f),
    ae_productRadialPhase_section ϑ hv t f] with x ho hT hi
  rw [productRadialConjugate, ho, hT, hi]

private theorem radialBochner_norm_sq {μ : Measure X} (f : Lp RadialScalarL2 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

/-- Scalar strong free limits with a common scalar lift to product strong limits. -/
theorem productRadialConjugate_tendsto {μ : Measure X} (ϑ : Cutoff) {v : X → Space3}
    (hv : Measurable v) (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    {l : Filter ℝ} [l.IsCountablyGenerated] (z : ℂ)
    (hscalar : ∀ (q : Space3) (a : RadialScalarL2),
      Tendsto (fun t => freeRadialPhase ϑ q (-t) (T (freeRadialPhase ϑ q t a))) l (𝓝 (z • a)))
    (f : RadialProductL2 μ) :
    Tendsto (fun t => productRadialConjugate ϑ hv T t f) l (𝓝 (z • f)) := by
  let H := radialFubini μ f
  let G (t : ℝ) := radialFubini μ (productRadialConjugate ϑ hv T t f - z • f)
  have hsection (t : ℝ) : ∀ᵐ x ∂μ,
      G t x = freeRadialPhase ϑ (v x) (-t)
        (T (freeRadialPhase ϑ (v x) t (H x))) - z • H x := by
    let A := radialFubini μ (productRadialConjugate ϑ hv T t f)
    have he : G t = A - z • H := by simp only [G, A, H, map_sub, map_smul]
    rw [he]
    filter_upwards [Lp.coeFn_sub A (z • H), Lp.coeFn_smul z H,
      ae_radialFubini (productRadialConjugate ϑ hv T t f), ae_radialFubini f,
      ae_productRadialConjugate_section ϑ hv T t f] with x hs hz ho hi ht
    rw [hs, Pi.sub_apply, hz, Pi.smul_apply]
    change A x - z • H x = _
    rw [show A x = radialSection (productRadialConjugate ϑ hv T t f) x from ho, ht,
      ← show H x = radialSection f x from hi]
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have hlimit : ∀ᵐ x ∂μ, Tendsto (fun n => ‖G (u n) x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr (fun n : ℕ => hsection (u n))] with x hx
    have ht := (tendsto_iff_dist_tendsto_zero.mp ((hscalar (v x) (H x)).comp hu)).pow 2
    simpa only [Function.comp_apply, dist_eq_norm, zero_pow (by decide : (2 : ℕ) ≠ 0), hx] using ht
  have hdom : Integrable (fun x => ((‖T‖ + ‖z‖) * ‖H x‖) ^ 2) μ := by
    simp only [mul_pow]
    exact ((Lp.memLp H).integrable_norm_pow (by norm_num)).const_mul _
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖‖G (u n) x‖ ^ 2‖ ≤ ((‖T‖ + ‖z‖) * ‖H x‖) ^ 2 := by
    filter_upwards [hsection (u n)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), hx]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [add_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [(freeRadialPhase ϑ (v x) (-u n)).norm_map, norm_smul]
    exact add_le_add
      (by simpa only [(freeRadialPhase ϑ (v x) (u n)).norm_map] using
        T.le_opNorm (freeRadialPhase ϑ (v x) (u n) (H x))) le_rfl
  have hdct := tendsto_integral_of_dominated_convergence
    (fun x => ((‖T‖ + ‖z‖) * ‖H x‖) ^ 2)
    (fun n => (Lp.aestronglyMeasurable (G (u n))).norm.pow 2) hdom hbound hlimit
  have hsquares : Tendsto (fun n => ‖G (u n)‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simp_rw [radialBochner_norm_sq]
    simpa only [integral_zero, Pi.pow_apply] using hdct
  have hnorm := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsquares
  rw [Real.sqrt_zero] at hnorm
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine hnorm.congr' (Eventually.of_forall fun n => ?_)
  change Real.sqrt (‖G (u n)‖ ^ 2) = dist (productRadialConjugate ϑ hv T (u n) f) (z • f)
  rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  exact (radialFubini μ).norm_map _

/-- The fixed-width lifted conjugate converges to the signed imaginary identity. -/
theorem productRadialFourierOperator_free_conjugates {μ : Measure X} (ϑ : Cutoff)
    {v : X → Space3} (hv : Measurable v) {w : ℝ} (hw : 0 < w) (outgoing : Bool)
    (f : RadialProductL2 μ) :
    Tendsto (fun t => productRadialConjugate ϑ hv (radialFourierOperator ϑ w) t f)
      (if outgoing then atTop else atBot)
      (𝓝 ((if outgoing then Complex.I else -Complex.I) • f)) := by
  let _ : (if outgoing then (atTop : Filter ℝ) else atBot).IsCountablyGenerated := by
    cases outgoing <;> dsimp <;> infer_instance
  exact productRadialConjugate_tendsto ϑ hv _ _
    (fun q a => radialFourierOperator_free_conjugates ϑ q hw outgoing a) f

/-- The exact star lifted conjugate has the same signed free limits. -/
theorem productStarRadialOperator_free_conjugates {μ : Measure X} (ϑ : Cutoff)
    {v : X → Space3} (hv : Measurable v) (outgoing : Bool) (f : RadialProductL2 μ) :
    Tendsto (fun t => productRadialConjugate ϑ hv (starRadialOperator ϑ) t f)
      (if outgoing then atTop else atBot)
      (𝓝 ((if outgoing then Complex.I else -Complex.I) • f)) := by
  let _ : (if outgoing then (atTop : Filter ℝ) else atBot).IsCountablyGenerated := by
    cases outgoing <;> dsimp <;> infer_instance
  exact productRadialConjugate_tendsto ϑ hv _ _
    (fun q a => starRadialOperator_free_conjugates ϑ q outgoing a) f

end QG.Scalar.Scattering
