import QG.ScalarModel.BlackHoles.SpatialGuard
import QG.Scalar.Fields.Occupation.TripleForm
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Holder

/-! Partial inverse Fourier transform on the two tagged legs in the spatial guard. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Fields
open ScalarModel BH
set_option maxHeartbeats 800000

private abbrev MomentumPair := Space3 × Space3
private abbrev EuclideanPair := WithLp 2 MomentumPair

private def pairEmbedding {n : ℕ} (i t : Fin n) (hit : i ≠ t) : Fin 2 ↪ Fin n where
  toFun := ![i, t]
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all

private abbrev PairSpectators {n : ℕ} (i t : Fin n) (hit : i ≠ t) :=
  {u : Fin n // u ∉ Set.range (pairEmbedding i t hit)} → Space3

private def pairIndexEquiv {n : ℕ} (i t : Fin n) (hit : i ≠ t) :
    Fin 2 ⊕ {u : Fin n // u ∉ Set.range (pairEmbedding i t hit)} ≃ Fin n :=
  (Equiv.sumCongr (Equiv.ofInjective _ (pairEmbedding i t hit).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (pairEmbedding i t hit)))

private def pairSelectedChart {n : ℕ} (i t : Fin n) (hit : i ≠ t) :
    Shell n ≃ᵐ (Fin 2 → Space3) × PairSpectators i t hit :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Space3)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Space3) (pairIndexEquiv i t hit))).symm

private def pairChart {n : ℕ} (i t : Fin n) (hit : i ≠ t) :
    Shell n ≃ᵐ PairSpectators i t hit × MomentumPair :=
  (pairSelectedChart i t hit).trans
    ((MeasurableEquiv.finTwoArrow.prodCongr (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodComm)

private theorem pairChart_preserving {n : ℕ} (i t : Fin n) (hit : i ≠ t) :
    MeasurePreserving (pairChart i t hit) volume (volume.prod volume) := by
  have hs : MeasurePreserving (pairSelectedChart i t hit).symm volume volume :=
    (measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure Space3))
      (pairIndexEquiv i t hit)).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ => (volume : Measure Space3)))
  exact Measure.measurePreserving_swap.comp
    (((volume_preserving_finTwoArrow Space3).prod (MeasurePreserving.id volume)).comp
      (hs.symm (pairSelectedChart i t hit).symm))

private theorem pairChart_apply {n : ℕ} (i t : Fin n) (hit : i ≠ t) (k : Shell n) :
    pairChart i t hit k =
      ((fun u : {u : Fin n // u ∉ Set.range (pairEmbedding i t hit)} => k u), (k i, k t)) := rfl

private theorem pairChart_replace {n : ℕ} (i t : Fin n) (hit : i ≠ t) (k : Shell n)
    (p : MomentumPair) :
    (pairChart i t hit).symm ((pairChart i t hit k).1, p) =
      Function.update (Function.update k i p.1) t p.2 := by
  apply (pairChart i t hit).injective
  rw [MeasurableEquiv.apply_symm_apply, pairChart_apply, pairChart_apply]
  congr 1
  · funext u
    have hi : u.val ≠ i := fun h => u.property ⟨0, h.symm⟩
    have ht : u.val ≠ t := fun h => u.property ⟨1, h.symm⟩
    simp [Function.update_of_ne, hi, ht]
  · simp [Function.update_of_ne, hit]

private def guardMomentumCell (c : Constants) (a b : ℕ) : Set MomentumPair :=
  {p | Guard.leg c p.1 = Guard.cellEnergy a ∧ Guard.leg c p.2 = Guard.cellEnergy b}

private theorem guardMomentumCell_measurable (c : Constants) (a b : ℕ) :
    MeasurableSet (guardMomentumCell c a b) := by
  have h : Measurable (Guard.leg c) :=
    measurable_rounded.comp (continuous_const.mul continuous_norm).measurable
  exact (measurableSet_eq_fun (h.comp measurable_fst) measurable_const).inter
    (measurableSet_eq_fun (h.comp measurable_snd) measurable_const)

private theorem guardMomentumCell_finite (c : Constants) (a b : ℕ) :
    volume (guardMomentumCell c a b) < ∞ := by
  let C := (64 / 65 : ℝ)^16 * c.length
  have hC : 0 < C :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hbound (q : Space3) (m : ℕ) (he : Guard.leg c q = Guard.cellEnergy m) :
      q ∈ Metric.closedBall (0 : Space3) (Guard.cellEnergy m / C) := by
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hC, mul_comm]
    have hfreq : 0 ≤ frequency c q := by unfold frequency Constants.length; positivity
    have hlo : (64 / 65 : ℝ)^16 * frequency c q ≤ Guard.leg c q := (rounded_bounds hfreq).1
    simpa only [he, frequency, C, mul_assoc] using hlo
  refine (measure_mono (t := Metric.closedBall (0 : Space3) (Guard.cellEnergy a / C) ×ˢ
    Metric.closedBall (0 : Space3) (Guard.cellEnergy b / C)) ?_).trans_lt
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).measure_lt_top
  exact fun p hp => ⟨hbound p.1 a hp.1, hbound p.2 b hp.2⟩

private theorem integral_inverse_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf : Integrable f) (φ : 𝓢(E, ℂ)) :
    (∫ x, φ x * 𝓕⁻ f x) = ∫ ξ, (𝓕⁻ φ) ξ * f ξ := by
  have hcont : Continuous (fun z : E × E => ((-innerₗ E) z.1) z.2) := by
    change Continuous (fun z : E × E => -⟪z.1, z.2⟫_ℝ)
    fun_prop
  have hflip : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) Real.continuous_fourierChar hcont hf φ.integrable
  rw [hflip] at hs
  change (∫ ξ, 𝓕⁻ f ξ • φ ξ) = ∫ x, f x • 𝓕⁻ (⇑φ) x at hs
  simpa only [smul_eq_mul, mul_comm, SchwartzMap.fourierInv_coe] using hs

private theorem inverse_eq_Lp_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    (𝓕⁻ f) =ᵐ[volume] ((𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) := by
  let F : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ (hf₂.toLp f)
  have hbounded : (Real.Lp.fourierTransformInv (memLp_one_iff_integrable.mpr hf).toLp :
      E → ℂ) = 𝓕⁻ f := Real.Lp.fourierTransformInv_toLp _
  have hcont : Continuous (𝓕⁻ f) := by
    rw [← hbounded]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro φ hφ hφc
  let ψ : E → ℂ := Complex.ofRealCLM ∘ φ
  have hψc : HasCompactSupport ψ := hφc.comp_left (map_zero _)
  let Ψ := hψc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  change (∫ x, Ψ x * 𝓕⁻ f x) = ∫ x, Ψ x * F x
  rw [integral_inverse_pairing hf Ψ]
  calc
    (∫ ξ, (𝓕⁻ Ψ) ξ * f ξ) = ∫ ξ, (𝓕⁻ Ψ) ξ * hf₂.toLp f ξ := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with ξ hξ
      rw [hξ]
    _ = ∫ x, Ψ x * F x := by
      have he := congrArg (fun T : TemperedDistribution E ℂ => T Ψ)
        (Lp.fourierInv_toTemperedDistribution_eq (hf₂.toLp f))
      simpa only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
        smul_eq_mul, F] using he

private theorem toLp_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, ← lpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private def pairFourierPhase (p x : MomentumPair) : ℂ :=
  cis (⟪p.1, x.1⟫_ℝ + ⟪p.2, x.2⟫_ℝ)

private def pairInverse (f : MomentumPair → ℂ) (x : MomentumPair) : ℂ :=
  (∫ p, pairFourierPhase p x * f p) / (2 * Real.pi)^3

private theorem pairInverse_eq (f : MomentumPair → ℂ) (x : EuclideanPair) :
    pairInverse f x.ofLp =
      ((2 * Real.pi : ℝ)^3)⁻¹ • (𝓕⁻ (f ∘ (WithLp.ofLp : EuclideanPair → MomentumPair))) ((2 * Real.pi)⁻¹ • x) := by
  have hvol := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Space3 Space3
  have hpos : 0 < (2 * Real.pi) := by positivity
  have he : (∫ p, pairFourierPhase p x.ofLp * f p) =
      (𝓕⁻ (f ∘ (WithLp.ofLp : EuclideanPair → MomentumPair))) ((2 * Real.pi)⁻¹ • x) := by
    rw [← hvol.integral_comp', Real.fourierInv_eq']
    apply integral_congr_ae (ae_of_all _ fun p => ?_)
    change pairFourierPhase p.ofLp x.ofLp * f p.ofLp =
      Complex.exp ((↑((2 * Real.pi) * ⟪p, (2 * Real.pi)⁻¹ • x⟫_ℝ) : ℂ) * Complex.I) • f p.ofLp
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, WithLp.prod_inner_apply]
    simp [pairFourierPhase, cis, smul_eq_mul, mul_comm Complex.I]
  rw [pairInverse, he]
  rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  norm_num

private theorem pairInverse_memLp_mass {f : MomentumPair → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 volume) :
    MemLp (pairInverse f) 2 volume ∧
      (∫ x, ‖pairInverse f x‖^2) = ∫ p, ‖f p‖^2 := by
  let E := EuclideanPair
  let e : E ≃ᵐ MomentumPair := (MeasurableEquiv.toLp 2 _).symm
  have he : MeasurePreserving e volume volume :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Space3 Space3
  let fE : E → ℂ := f ∘ e
  have hf₁ : Integrable fE := (he.integrable_comp_emb e.measurableEmbedding).2 h₁
  have hf₂ : MemLp fE 2 volume := h₂.comp_measurePreserving he
  let F : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ (hf₂.toLp fE)
  let R : ℝ := 2 * Real.pi
  have hR : 0 < R := by unfold R; positivity
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure E) (inv_ne_zero hR.ne')
  let Fscaled : E → ℂ := fun x => (R^3)⁻¹ • F (R⁻¹ • x)
  have hscaled : pairInverse f ∘ e =ᵐ[volume] Fscaled := by
    filter_upwards [hq.ae (inverse_eq_Lp_ae hf₁ hf₂)] with x hx
    exact (pairInverse_eq f x).trans (congrArg ((R^3)⁻¹ • ·) hx)
  have hF := Lp.memLp F
  have hF_sq : Integrable (fun x => ‖F x‖^2) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hMeas : AEStronglyMeasurable Fscaled volume :=
    (hF.aestronglyMeasurable.comp_quasiMeasurePreserving hq).const_smul ((R^3)⁻¹)
  have hInt : Integrable (fun x => ‖Fscaled x‖ ^ 2) := by
    have hscale : 0 ≤ (R^3)⁻¹ := inv_nonneg.mpr (pow_nonneg hR.le _)
    simpa only [Fscaled, norm_smul, mul_pow, Real.norm_of_nonneg hscale]
      using (hF_sq.comp_smul (inv_ne_zero hR.ne')).const_mul (((R^3)⁻¹)^2)
  have hL₂ := (memLp_two_iff_integrable_sq_norm hMeas).2 hInt
  have hInv₂ : MemLp (pairInverse f ∘ e) 2 volume := hL₂.ae_eq hscaled.symm
  have hMass : (∫ x, ‖Fscaled x‖^2) = ∫ p, ‖fE p‖^2 := by
    simp only [Fscaled, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖F x‖^2) hR.le, smul_eq_mul]
    have hdim : Module.finrank ℝ E = 6 := by
      rw [(WithLp.linearEquiv 2 ℝ MomentumPair).finrank_eq, Module.finrank_prod]
      norm_num [finrank_euclideanSpace]
    rw [hdim, ← mul_assoc]
    have hfactor : ((R^3)⁻¹)^2 * R^6 = 1 := by field_simp [hR.ne']
    rw [hfactor, one_mul, ← toLp_norm_sq hF, Lp.toLp_coeFn, ← toLp_norm_sq hf₂]
    exact congrArg (· ^ 2) ((Lp.fourierTransformₗᵢ E ℂ).symm.norm_map _)
  refine ⟨?_, ?_⟩
  · exact hInv₂.comp_measurePreserving (he.symm e) |> fun h => by simpa [Function.comp_def] using h
  · calc
      _ = ∫ x : E, ‖pairInverse f (e x)‖^2 := (he.integral_comp' _).symm
      _ = ∫ x : E, ‖Fscaled x‖^2 :=
        integral_congr_ae (hscaled.mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
      _ = ∫ p : E, ‖fE p‖^2 := hMass
      _ = _ := he.integral_comp' (fun p => ‖f p‖^2)

private theorem continuous_pairFourierPhase : Continuous (fun z : MomentumPair × MomentumPair =>
    pairFourierPhase z.1 z.2) := by
  unfold pairFourierPhase cis
  fun_prop

private theorem pairFourierPhase_norm (p x : MomentumPair) : ‖pairFourierPhase p x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem integrable_pairFourierPhase_mul {f : MomentumPair → ℂ} (hf : Integrable f)
    (x : MomentumPair) : Integrable (fun p => pairFourierPhase p x * f p) := by
  have hc : Continuous (fun p : MomentumPair => (p, x)) := continuous_id.prodMk continuous_const
  have hm : Measurable (fun p => pairFourierPhase p x) := (continuous_pairFourierPhase.comp hc).measurable
  exact hf.mono (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun p => by rw [norm_mul, pairFourierPhase_norm, one_mul])

private def partialInverse {X : Type*} (c : Constants) (a b : ℕ)
    (f : X × MomentumPair → ℂ) (z : X × MomentumPair) : ℂ :=
  pairInverse ((guardMomentumCell c a b).indicator (fun p => f (z.1, p))) z.2

private theorem partialInverse_measurable {X : Type*} [MeasurableSpace X] (c : Constants) (a b : ℕ)
    {f : X × MomentumPair → ℂ} (hf : Measurable f) :
    Measurable (partialInverse c a b f) := by
  have hp : Measurable (fun z : (X × MomentumPair) × MomentumPair => (z.2, z.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hphase₀ : Measurable (fun z : MomentumPair × MomentumPair => pairFourierPhase z.1 z.2) :=
    continuous_pairFourierPhase.measurable
  have hphase := hphase₀.comp hp
  have hinput : Measurable (fun z : (X × MomentumPair) × MomentumPair =>
      (guardMomentumCell c a b).indicator (fun p => f (z.1.1, p)) z.2) := by
    change Measurable ((Prod.snd ⁻¹' guardMomentumCell c a b).indicator
      (fun z : (X × MomentumPair) × MomentumPair => f (z.1.1, z.2)))
    have hproj : Measurable (fun z : (X × MomentumPair) × MomentumPair => (z.1.1, z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact (hf.comp hproj).indicator ((guardMomentumCell_measurable c a b).preimage measurable_snd)
  have hi := (hphase.mul hinput).stronglyMeasurable.integral_prod_right' (ν := volume)
  exact hi.measurable.div_const _

private theorem partialInverse_congr_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (c : Constants) (a b : ℕ) {f g : X × MomentumPair → ℂ}
    (h : f =ᵐ[μ.prod volume] g) :
    partialInverse c a b f =ᵐ[μ.prod volume] partialInverse c a b g := by
  have he := Measure.ae_ae_eq_curry_of_prod h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with z hz
  unfold partialInverse pairInverse
  congr 1
  apply integral_congr_ae
  filter_upwards [hz] with p hp
  by_cases hm : p ∈ guardMomentumCell c a b
  · simp only [Set.indicator_of_mem hm, Function.curry] at hp ⊢
    rw [hp]
  · simp [Set.indicator_of_notMem hm]

private theorem partialInput_slices {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (c : Constants) (a b : ℕ) {f : X × MomentumPair → ℂ} (hf : MemLp f 2 (μ.prod volume)) :
    ∀ᵐ x ∂μ, MemLp (fun p => f (x, p)) 2 volume ∧
      Integrable ((guardMomentumCell c a b).indicator (fun p => f (x, p))) := by
  have hs := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hs.prod_right_ae] with x hx h₂
  have h : MemLp (fun p => f (x, p)) 2 volume := (memLp_two_iff_integrable_sq_norm hx).2 h₂
  refine ⟨h, (integrable_indicator_iff (guardMomentumCell_measurable c a b)).2 ?_⟩
  let _ : IsFiniteMeasure ((volume : Measure MomentumPair).restrict (guardMomentumCell c a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact guardMomentumCell_finite c a b⟩
  exact (h.restrict _).integrable (by norm_num)

private theorem partialInverse_memLp_mass_of_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] (c : Constants) (a b : ℕ) {f : X × MomentumPair → ℂ}
    (hf : MemLp f 2 (μ.prod volume)) (hm : Measurable f) :
    MemLp (partialInverse c a b f) 2 (μ.prod volume) ∧
      (∫ z, ‖partialInverse c a b f z‖^2 ∂μ.prod volume) =
        ∫ z in Prod.snd ⁻¹' guardMomentumCell c a b, ‖f z‖^2 ∂μ.prod volume := by
  let C := guardMomentumCell c a b
  let g := (Prod.snd ⁻¹' C).indicator f
  let u := partialInverse c a b f
  have hC : MeasurableSet C := guardMomentumCell_measurable c a b
  have hG := hf.indicator (hC.preimage measurable_snd).nullMeasurableSet
  have hg : Integrable (fun z => ‖g z‖^2) (μ.prod volume) :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have hu : AEStronglyMeasurable u (μ.prod volume) :=
    (partialInverse_measurable c a b hm).aestronglyMeasurable
  have hs : ∀ᵐ x ∂μ, Integrable (fun p => ‖u (x, p)‖^2) ∧
      (∫ p, ‖u (x, p)‖^2) = ∫ p, ‖g (x, p)‖^2 := by
    filter_upwards [partialInput_slices c a b hf] with x hx
    obtain ⟨hLp, he⟩ := pairInverse_memLp_mass hx.2 (hx.1.indicator hC.nullMeasurableSet)
    exact ⟨(memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).1 hLp, he⟩
  have huSq : Integrable (fun z => ‖u z‖^2) (μ.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun z => ‖u z‖^2) (μ.prod volume) := hu.norm.pow 2
    apply (integrable_prod_iff hmeas).2
    refine ⟨hs.mono fun _ hx => hx.1, ?_⟩
    have hgNorm := hg.integral_norm_prod_left
    simp only [Real.norm_of_nonneg (sq_nonneg _)] at hgNorm ⊢
    exact hgNorm.congr (hs.mono fun _ hx => hx.2.symm)
  refine ⟨(memLp_two_iff_integrable_sq_norm hu).2 huSq, ?_⟩
  calc
    _ = ∫ x, ∫ p, ‖u (x, p)‖^2 ∂volume ∂μ := integral_prod _ huSq
    _ = ∫ x, ∫ p, ‖g (x, p)‖^2 ∂volume ∂μ := integral_congr_ae (hs.mono fun _ hx => hx.2)
    _ = ∫ z, ‖g z‖^2 ∂μ.prod volume := (integral_prod _ hg).symm
    _ = _ := by
      rw [← integral_indicator (hC.preimage measurable_snd)]
      congr 1
      funext z
      by_cases hz : z ∈ Prod.snd ⁻¹' C <;> simp [g, hz]

private theorem partialInverse_memLp_mass {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] (c : Constants) (a b : ℕ) {f : X × MomentumPair → ℂ}
    (hf : MemLp f 2 (μ.prod volume)) :
    MemLp (partialInverse c a b f) 2 (μ.prod volume) ∧
      (∫ z, ‖partialInverse c a b f z‖^2 ∂μ.prod volume) =
        ∫ z in Prod.snd ⁻¹' guardMomentumCell c a b, ‖f z‖^2 ∂μ.prod volume := by
  have h := hf.aestronglyMeasurable.ae_eq_mk
  obtain ⟨hLp, hm⟩ := partialInverse_memLp_mass_of_measurable c a b (hf.ae_eq h)
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he := partialInverse_congr_ae c a b h
  refine ⟨hLp.ae_eq he.symm, ?_⟩
  rw [integral_congr_ae (he.mono fun _ hz => congrArg (fun v : ℂ => ‖v‖^2) hz), hm]
  exact integral_congr_ae (ae_restrict_of_ae (h.mono fun _ hz =>
    congrArg (fun v : ℂ => ‖v‖^2) hz.symm))

private theorem partialInverse_add_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (c : Constants) (a b : ℕ) {f g : X × MomentumPair → ℂ}
    (hf : MemLp f 2 (μ.prod volume)) (hg : MemLp g 2 (μ.prod volume)) :
    partialInverse c a b (f + g) =ᵐ[μ.prod volume]
      (partialInverse c a b f + partialInverse c a b g) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (partialInput_slices c a b hf),
    Measure.quasiMeasurePreserving_fst.ae (partialInput_slices c a b hg)] with z hz hw
  simp only [partialInverse, pairInverse, Pi.add_apply, Set.indicator_add, mul_add]
  rw [integral_add (integrable_pairFourierPhase_mul hz.2 _) (integrable_pairFourierPhase_mul hw.2 _),
    add_div]

private theorem partialInverse_smul {X : Type*} (c : Constants) (a b : ℕ)
    (q : ℂ) (f : X × MomentumPair → ℂ) (z : X × MomentumPair) :
    partialInverse c a b (q • f) z = q * partialInverse c a b f z := by
  have h (p : MomentumPair) :
      pairFourierPhase p z.2 * (guardMomentumCell c a b).indicator (fun p => q * f (z.1, p)) p =
        q * (pairFourierPhase p z.2 * (guardMomentumCell c a b).indicator (fun p => f (z.1, p)) p) := by
    by_cases hp : p ∈ guardMomentumCell c a b <;> simp [hp, mul_left_comm]
  simp only [partialInverse, pairInverse, Pi.smul_apply, smul_eq_mul, h, integral_const_mul, mul_div_assoc]

variable {n : ℕ}

private def shellTwoLegs (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ)
    (f : Shell n → ℂ) : Shell n → ℂ :=
  (partialInverse c a b (f ∘ (pairChart i t hit).symm)) ∘ pairChart i t hit

private theorem shellTwoLegs_eq (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ)
    (v : Sector n) (l : Spins n) (k : Shell n) :
    shellTwoLegs c i t hit a b (fun k => v k l) k = Guard.twoLegs c i t a b v k l := by
  unfold shellTwoLegs partialInverse pairInverse Guard.twoLegs
  simp only [Function.comp_apply]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ guardMomentumCell c a b
  · have hp' : Guard.leg c p.1 = Guard.cellEnergy a ∧ Guard.leg c p.2 = Guard.cellEnergy b := hp
    rw [Set.indicator_of_mem hp, ite_eq_left hp', pairChart_replace]
    rfl
  · have hp' : ¬ (Guard.leg c p.1 = Guard.cellEnergy a ∧ Guard.leg c p.2 = Guard.cellEnergy b) := hp
    rw [Set.indicator_of_notMem hp, ite_eq_right hp', mul_zero]

/-- The joint momentum cell of the two ordered legs. -/
def guardPairMomentumRegion (c : Constants) (i t : Fin n) (a b : ℕ) : Set (Shell n) :=
  {k | Guard.leg c (k i) = Guard.cellEnergy a ∧ Guard.leg c (k t) = Guard.cellEnergy b}

theorem guardPairMomentumRegion_measurable (c : Constants) (i t : Fin n) (a b : ℕ) :
    MeasurableSet (guardPairMomentumRegion c i t a b) := by
  have hi : Measurable (fun k : Shell n => k i) := measurable_pi_apply i
  have ht : Measurable (fun k : Shell n => k t) := measurable_pi_apply t
  have hs : Measurable (fun k : Shell n => (k i, k t)) := hi.prodMk ht
  show MeasurableSet ((fun k : Shell n => (k i, k t)) ⁻¹' guardMomentumCell c a b)
  exact (guardMomentumCell_measurable c a b).preimage hs

private theorem shellTwoLegs_memLp_mass (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ)
    {f : Shell n → ℂ} (hf : MemLp f 2 volume) :
    MemLp (shellTwoLegs c i t hit a b f) 2 volume ∧
      (∫ k, ‖shellTwoLegs c i t hit a b f k‖^2) =
        ∫ k in guardPairMomentumRegion c i t a b, ‖f k‖^2 := by
  let e := pairChart i t hit
  have he : MeasurePreserving e volume (volume.prod volume) := pairChart_preserving i t hit
  have hf' := hf.comp_measurePreserving (he.symm e)
  obtain ⟨hlp, hm⟩ := partialInverse_memLp_mass c a b hf'
  refine ⟨hlp.comp_measurePreserving he, ?_⟩
  change (∫ k, ‖partialInverse c a b (f ∘ e.symm) (e k)‖^2) = _
  rw [he.integral_comp' (fun z => ‖partialInverse c a b (f ∘ e.symm) z‖^2), hm]
  rw [← integral_indicator ((guardMomentumCell_measurable c a b).preimage measurable_snd),
    ← integral_indicator (guardPairMomentumRegion_measurable c i t a b), ← he.integral_comp' _]
  congr 1
  funext k
  have hh : e k ∈ Prod.snd ⁻¹' guardMomentumCell c a b ↔ k ∈ guardPairMomentumRegion c i t a b := Iff.rfl
  by_cases hk : k ∈ guardPairMomentumRegion c i t a b
  · rw [Set.indicator_of_mem (hh.mpr hk), Set.indicator_of_mem hk, Function.comp_apply,
      MeasurableEquiv.symm_apply_apply]
  · rw [Set.indicator_of_notMem (fun h => hk (hh.mp h)), Set.indicator_of_notMem hk]

/-- The pointwise partial inverse Fourier transform is in L² and has exactly the momentum cell's
mass in the full position space. -/
theorem guardTwoLegs_memLp_mass (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ)
    (v : Sector n) (l : Spins n) (hv : MemLp (fun k => v k l) 2 volume) :
    MemLp (fun k => Guard.twoLegs c i t a b v k l) 2 volume ∧
      (∫ k, ‖Guard.twoLegs c i t a b v k l‖^2) =
        ∫ k in guardPairMomentumRegion c i t a b, ‖v k l‖^2 := by
  have he := funext (shellTwoLegs_eq c i t hit a b v l)
  simpa only [he] using shellTwoLegs_memLp_mass c i t hit a b hv

private theorem shellTwoLegs_congr_ae (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ)
    {f g : Shell n → ℂ} (h : f =ᵐ[volume] g) :
    shellTwoLegs c i t hit a b f =ᵐ[volume] shellTwoLegs c i t hit a b g := by
  let e := pairChart i t hit
  have he := pairChart_preserving i t hit
  exact he.quasiMeasurePreserving.ae
    (partialInverse_congr_ae c a b ((he.symm e).quasiMeasurePreserving.ae h))

private def twoLegsLp (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ)
    (f : GuardShellL2 n) : GuardShellL2 n :=
  (shellTwoLegs_memLp_mass c i t hit a b (Lp.memLp f)).1.toLp
    (shellTwoLegs c i t hit a b f)

private theorem twoLegsLp_ae (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ)
    (f : GuardShellL2 n) :
    (twoLegsLp c i t hit a b f : Shell n → ℂ) =ᵐ[volume] shellTwoLegs c i t hit a b f :=
  MemLp.coeFn_toLp _

private theorem twoLegsLp_norm_le (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ)
    (f : GuardShellL2 n) : ‖twoLegsLp c i t hit a b f‖ ≤ ‖f‖ := by
  have he : ‖twoLegsLp c i t hit a b f‖^2 =
      ∫ k in guardPairMomentumRegion c i t a b, ‖f k‖^2 := by
    rw [twoLegsLp, toLp_norm_sq, (shellTwoLegs_memLp_mass c i t hit a b (Lp.memLp f)).2]
  have hf : ‖f‖^2 = ∫ k, ‖f k‖^2 := by
    simpa only [Lp.toLp_coeFn] using toLp_norm_sq (Lp.memLp f)
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hb := setIntegral_le_integral (s := guardPairMomentumRegion c i t a b) hi
    (ae_of_all _ fun k => sq_nonneg ‖f k‖)
  rw [← he, ← hf] at hb
  nlinarith [norm_nonneg (twoLegsLp c i t hit a b f), norm_nonneg f]

private theorem twoLegsLp_smul (c : Constants) (i t : Fin n) (hit : i ≠ t)
    (a b : ℕ) (q : ℂ) (f : GuardShellL2 n) :
    twoLegsLp c i t hit a b (q • f) = q • twoLegsLp c i t hit a b f := by
  let e := pairChart i t hit
  let u := (f : Shell n → ℂ) ∘ e.symm
  have hc := shellTwoLegs_congr_ae c i t hit a b (Lp.coeFn_smul q f)
  have hu : shellTwoLegs c i t hit a b (q • (f : Shell n → ℂ)) =ᵐ[volume]
      q • shellTwoLegs c i t hit a b f :=
    ae_of_all _ fun k => partialInverse_smul c a b q u (e k)
  have hleft := (twoLegsLp_ae c i t hit a b (q • f)).trans (hc.trans hu)
  have hright := (Lp.coeFn_smul q (twoLegsLp c i t hit a b f)).trans
    ((twoLegsLp_ae c i t hit a b f).mono fun _ h => congrArg (q * ·) h)
  exact Lp.ext (hleft.trans hright.symm)

/-- The volume L² operator for one ordered momentum cell on a fixed spin component. -/
def guardTwoLegsOp (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ) :
    GuardShellL2 n →L[ℂ] GuardShellL2 n := by
  let e := pairChart i t hit
  have he := pairChart_preserving i t hit
  let L : GuardShellL2 n →ₗ[ℂ] GuardShellL2 n :=
    { toFun := twoLegsLp c i t hit a b
      map_add' := fun f g => by
        have hc := shellTwoLegs_congr_ae c i t hit a b (Lp.coeFn_add f g)
        have hs : shellTwoLegs c i t hit a b ((f : Shell n → ℂ) + g) =ᵐ[volume]
            (shellTwoLegs c i t hit a b f + shellTwoLegs c i t hit a b g) :=
          he.quasiMeasurePreserving.ae (partialInverse_add_ae c a b
            ((Lp.memLp f).comp_measurePreserving (he.symm e))
            ((Lp.memLp g).comp_measurePreserving (he.symm e)))
        have hleft := (twoLegsLp_ae c i t hit a b (f + g)).trans (hc.trans hs)
        have hright := (Lp.coeFn_add (twoLegsLp c i t hit a b f) (twoLegsLp c i t hit a b g)).trans
          ((twoLegsLp_ae c i t hit a b f).add (twoLegsLp_ae c i t hit a b g))
        exact Lp.ext (hleft.trans hright.symm)
      map_smul' := twoLegsLp_smul c i t hit a b }
  refine L.mkContinuous 1 fun f => ?_
  change ‖twoLegsLp c i t hit a b f‖ ≤ 1 * ‖f‖
  rw [one_mul]
  exact twoLegsLp_norm_le c i t hit a b f

theorem guardTwoLegsOp_norm_le_one (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ) :
    ‖guardTwoLegsOp c i t hit a b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖twoLegsLp c i t hit a b f‖ ≤ 1 * ‖f‖
  rw [one_mul]
  exact twoLegsLp_norm_le c i t hit a b f

theorem guardTwoLegsOp_apply_toLp_ae (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ)
    (v : Sector n) (l : Spins n) (hv : MemLp (fun k => v k l) 2 volume) :
    (guardTwoLegsOp c i t hit a b (hv.toLp (fun k => v k l)) : Shell n → ℂ) =ᵐ[volume]
      fun k => Guard.twoLegs c i t a b v k l :=
  (twoLegsLp_ae c i t hit a b (hv.toLp _)).trans
    ((shellTwoLegs_congr_ae c i t hit a b hv.coeFn_toLp).trans
      (ae_of_all _ (shellTwoLegs_eq c i t hit a b v l)))

/-- The position cut used by the spatial guard. -/
def guardPairPositionRegion (c : Constants) (j : ℕ) (i t : Fin n) : Set (Shell n) :=
  {k | c.length * (r j)^(5/4 : ℝ) < ‖k i - k t‖}

theorem guardPairPositionRegion_measurable (c : Constants) (j : ℕ) (i t : Fin n) :
    MeasurableSet (guardPairPositionRegion c j i t) :=
  measurableSet_lt measurable_const (((measurable_pi_apply i).sub (measurable_pi_apply t)).norm)

private theorem regionIndicator_memLp {D : Set (Shell n)} (hD : MeasurableSet D) :
    MemLp (D.indicator (fun _ => (1 : ℂ))) ∞ volume :=
  memLp_top_of_bound (measurable_const.indicator hD).aestronglyMeasurable 1
    (ae_of_all _ fun k => by by_cases h : k ∈ D <;> simp [h])

private def regionOp {D : Set (Shell n)} (hD : MeasurableSet D) :
    GuardShellL2 n →L[ℂ] GuardShellL2 n :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 ((regionIndicator_memLp hD).toLp _)

private theorem regionOp_ae {D : Set (Shell n)} (hD : MeasurableSet D) (f : GuardShellL2 n) :
    (regionOp hD f : Shell n → ℂ) =ᵐ[volume] D.indicator f := by
  let m := D.indicator (fun _ => (1 : ℂ))
  let hm : MemLp m ∞ volume := regionIndicator_memLp hD
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (hm.toLp m) f).trans
    (hm.coeFn_toLp.mono fun k hk => by
      simp only [ContinuousLinearMap.mul_apply', hk]
      by_cases h : k ∈ D <;> simp [m, h])

private theorem regionOp_norm_le_one {D : Set (Shell n)} (hD : MeasurableSet D) :
    ‖regionOp hD‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [regionOp_ae hD f] with k hk
  by_cases h : k ∈ D <;> simp [hk, h]

/-- The partial inverse Fourier transform followed by the spatial guard's position cut. -/
def guardRestrictedTwoLegsOp (c : Constants) (j : ℕ) (i t : Fin n) (hit : i ≠ t) (a b : ℕ) :
    GuardShellL2 n →L[ℂ] GuardShellL2 n :=
  regionOp (guardPairPositionRegion_measurable c j i t) ∘L guardTwoLegsOp c i t hit a b

theorem guardRestrictedTwoLegsOp_norm_le_one (c : Constants) (j : ℕ) (i t : Fin n) (hit : i ≠ t)
    (a b : ℕ) : ‖guardRestrictedTwoLegsOp c j i t hit a b‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (regionOp_norm_le_one _) (norm_nonneg _)).trans ?_
  simpa only [one_mul] using guardTwoLegsOp_norm_le_one c i t hit a b

theorem guardRestrictedTwoLegsOp_apply_toLp_ae (c : Constants) (j : ℕ) (i t : Fin n) (hit : i ≠ t)
    (a b : ℕ) (v : Sector n) (l : Spins n) (hv : MemLp (fun k => v k l) 2 volume) :
    (guardRestrictedTwoLegsOp c j i t hit a b (hv.toLp (fun k => v k l)) : Shell n → ℂ) =ᵐ[volume]
      (guardPairPositionRegion c j i t).indicator (fun k => Guard.twoLegs c i t a b v k l) := by
  refine (regionOp_ae (guardPairPositionRegion_measurable c j i t) _).trans ?_
  filter_upwards [guardTwoLegsOp_apply_toLp_ae c i t hit a b v l hv] with k hk
  by_cases h : k ∈ guardPairPositionRegion c j i t <;> simp [h, hk]

theorem guardRestrictedTwoLegsOp_norm_sq (c : Constants) (j : ℕ) (i t : Fin n) (hit : i ≠ t)
    (a b : ℕ) (v : Sector n) (l : Spins n) (hv : MemLp (fun k => v k l) 2 volume) :
    ‖guardRestrictedTwoLegsOp c j i t hit a b (hv.toLp (fun k => v k l))‖^2 =
      ∫ k in guardPairPositionRegion c j i t, ‖Guard.twoLegs c i t a b v k l‖^2 := by
  let g := guardRestrictedTwoLegsOp c j i t hit a b (hv.toLp (fun k => v k l))
  have he := guardRestrictedTwoLegsOp_apply_toLp_ae c j i t hit a b v l hv
  change ‖g‖^2 = _
  rw [← integral_indicator (guardPairPositionRegion_measurable c j i t)]
  calc
    _ = ∫ k, ‖g k‖^2 := by simpa only [Lp.toLp_coeFn] using toLp_norm_sq (Lp.memLp g)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [he] with k hk
      change g k = _ at hk
      rw [hk]
      by_cases h : k ∈ guardPairPositionRegion c j i t <;> simp [h]

/-- The spatial cut retains at most the momentum cell's mass, including the guard's exact
coefficient on active cells. -/
theorem guardCellPair_le (c : Constants) (j : ℕ) (i t : Fin n) (hit : i ≠ t)
    (v : Sector n) (hv : ∀ l, MemLp (fun k => v k l) 2 volume) (p : ℕ × ℕ) :
    Guard.cellPair c j i t v p ≤
      if Guard.cellEnergy p.1 ∈ Guard.spatialBand j ∧ Guard.cellEnergy p.2 ∈ Guard.spatialBand j then
        Guard.cellEnergy p.1 * Guard.cellEnergy p.2 / (r j)^2 *
          ∫ k in guardPairMomentumRegion c i t p.1 p.2, ∑ l, ‖v k l‖^2
      else 0 := by
  simp only [Guard.cellPair]
  split_ifs
  · apply mul_le_mul_of_nonneg_left _ (by unfold Guard.cellEnergy; positivity)
    change (∫ k in guardPairPositionRegion c j i t, ∑ l, ‖Guard.twoLegs c i t p.1 p.2 v k l‖^2) ≤ _
    have hm (l : Spins n) := guardTwoLegs_memLp_mass c i t hit p.1 p.2 v l (hv l)
    have hi (l : Spins n) := (memLp_two_iff_integrable_sq_norm (hm l).1.aestronglyMeasurable).1 (hm l).1
    have hf (l : Spins n) := (memLp_two_iff_integrable_sq_norm (hv l).aestronglyMeasurable).1 (hv l)
    rw [integral_finsetSum _ (fun l _ => (hi l).restrict), integral_finsetSum _ (fun l _ => (hf l).restrict)]
    apply Finset.sum_le_sum
    intro l _
    exact (setIntegral_le_integral (hi l) (ae_of_all _ fun _ => sq_nonneg _)).trans_eq (hm l).2
  · exact le_rfl

end QG.Scalar.Fields
