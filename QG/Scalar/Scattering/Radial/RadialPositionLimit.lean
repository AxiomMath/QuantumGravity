import QG.Canonical.RadialDelay
import QG.Scalar.Scattering.PhaseSpace.PairSpectralMeasure
import QG.Scalar.Scattering.Radial.RadialScalarWaves
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import QG.Scalar.Scattering.LateTime.Groups.LogMassOscillation
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Local decay under the exact free log-mass dispersion. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private abbrev ScalarL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- The exact free evolution is weakly zero at both ends on the entire
Lebesgue log-mass fibre. -/
theorem freeRadialPhase_weak_cocompact (ϑ : Cutoff) (P : Space3) (f g : ScalarL2) :
    Tendsto (fun t : ℝ => ⟪g, freeRadialPhase ϑ P t f⟫_ℂ) (cocompact ℝ) (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ => -t) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact
  refine ((tendsto_logMass_oscillation ϑ P (fun y => ⟪g y, f y⟫_ℂ)).comp hneg).congr ?_
  intro t
  rw [Function.comp_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [freeRadialPhase_ae ϑ P t f] with y hy
  simp only [hy, freeRadialColumn, ← smul_eq_mul, inner_smul_right, neg_smul]

private theorem compactOperator_tendsto_zero_of_weak {ι H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {l : Filter ι} {u : ι → H} (T : H →L[ℂ] K) (hT : IsCompactOperator T)
    {R : ℝ} (hbound : ∀ᶠ i in l, ‖u i‖ ≤ R)
    (hweak : ∀ w : H, Tendsto (fun i => ⟪w, u i⟫_ℂ) l (𝓝 0)) :
    Tendsto (fun i => T (u i)) l (𝓝 0) := by
  have hcompact : IsCompactOperator T.toLinearMap := hT
  obtain ⟨C, hC, hsub⟩ := hcompact.image_closedBall_subset_compact R
  apply hC.tendsto_nhds_of_unique_mapClusterPt
  · apply hbound.mono
    intro i hi
    exact hsub ⟨u i, Metric.mem_closedBall.mpr (by rwa [dist_zero_right]), rfl⟩
  · intro z _ hz
    have hcluster : MapClusterPt ⟪z, z⟫_ℂ l (fun i => ⟪z, T (u i)⟫_ℂ) :=
      hz.continuousAt_comp (continuous_const.inner continuous_id).continuousAt
    have hlimit : Tendsto (fun i => ⟪z, T (u i)⟫_ℂ) l (𝓝 0) := by
      simpa only [ContinuousLinearMap.adjoint_inner_left] using hweak (T.adjoint z)
    exact inner_self_eq_zero.mp (eq_of_nhds_neBot (hcluster.clusterPt.mono hlimit).neBot)

/-- Any compact fibre operator vanishes strongly after the exact free
conjugation in both time directions. -/
theorem compact_radial_conjugate_tendsto (ϑ : Cutoff) (P : Space3)
    (T : ScalarL2 →L[ℂ] ScalarL2) (hT : IsCompactOperator T) (f : ScalarL2) :
    Tendsto (fun t : ℝ => freeRadialPhase ϑ P (-t) (T (freeRadialPhase ϑ P t f)))
      (cocompact ℝ) (𝓝 0) := by
  have h := compactOperator_tendsto_zero_of_weak T hT (R := ‖f‖)
    (Eventually.of_forall fun t => ((freeRadialPhase ϑ P t).norm_map f).le)
    (fun w => freeRadialPhase_weak_cocompact ϑ P f w)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [(freeRadialPhase ϑ P _).norm_map] using tendsto_zero_iff_norm_tendsto_zero.mp h

private theorem measurable_cis {X : Type*} [MeasurableSpace X] {p : X → ℝ}
    (hp : Measurable p) : Measurable (fun x => cis (p x)) :=
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hp))

private theorem integrable_cis_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : X → ℝ} (hp : Measurable p) {f : X → ℂ} (hf : Integrable f μ) :
    Integrable (fun x => cis (p x) * f x) μ := by
  refine hf.mono ((measurable_cis hp).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by
    rw [norm_mul, show ‖cis (p x)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]

private theorem continuous_radialMomentum (ϑ : Cutoff) (P : Space3) :
    Continuous (momentumAt ϑ P) := by unfold momentumAt massAt; fun_prop

/-- Integrating arbitrary transverse fibre variables preserves absolute
log-mass oscillation decay, including both signs of time. -/
theorem tendsto_radial_product_oscillation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (ϑ : Cutoff) (P : Space3)
    {f : X × ℝ → ℂ} (hf : Integrable f (μ.prod volume)) :
    Tendsto (fun t : ℝ =>
      ∫ z, cis (-(t * (momentumAt ϑ P z.2).1)) * f z ∂μ.prod volume)
      (cocompact ℝ) (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ => -t) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact
  refine ((tendsto_logMass_oscillation ϑ P (fun y => ∫ x, f (x, y) ∂μ)).comp hneg).congr ?_
  intro t
  have hphase : Measurable (fun z : X × ℝ => -(t * (momentumAt ϑ P z.2).1)) :=
    (measurable_const.mul ((continuous_radialMomentum ϑ P).fst.measurable.comp measurable_snd)).neg
  rw [Function.comp_apply, integral_prod_symm _ (integrable_cis_mul hphase hf)]
  simp_rw [integral_const_mul, neg_mul]

private theorem measurable_radialFirstMomentum (ϑ : Cutoff) (P : Space3) :
    Measurable (fun z : Angle × ℝ => boostedRestPair (momentumAt ϑ P z.2) z.1 0) :=
  (measurable_pi_apply 0).comp (measurable_boostedRestPair.comp
    (((continuous_radialMomentum ϑ P).measurable.comp measurable_snd).prodMk measurable_fst))

local instance radialPositionPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private def pairPositionPhase (ϑ : Cutoff) (P : Space3) (x : Space3)
    (z : Angle × ℝ) : ℝ :=
  (2 * Real.pi) * ⟪boostedRestPair (momentumAt ϑ P z.2) z.1 0, x⟫_ℝ

private def pairTimePhase (ϑ : Cutoff) (P : Space3) (t : ℝ) (z : Angle × ℝ) : ℝ :=
  -(t * (momentumAt ϑ P z.2).1)

private theorem measurable_pairPositionPhase (ϑ : Cutoff) (P : Space3) :
    Measurable (fun z : Space3 × (Angle × ℝ) => pairPositionPhase ϑ P z.1 z.2) :=
  measurable_const.mul (((measurable_radialFirstMomentum ϑ P).comp measurable_snd).inner
    measurable_fst)

private theorem measurable_pairTimePhase (ϑ : Cutoff) (P : Space3) (t : ℝ) :
    Measurable (pairTimePhase ϑ P t) :=
  (measurable_const.mul ((continuous_radialMomentum ϑ P).fst.measurable.comp measurable_snd)).neg

/-- The inverse Fourier integral of a pair at fixed spatial total, in the
relative position variable, with its exact free phase. The input column
includes any density factor of the chosen radial chart. -/
def relativePairPosition (ϑ : Cutoff) (P : Space3) (f : Angle × ℝ → ℂ)
    (t : ℝ) (x : Space3) : ℂ :=
  ∫ z, cis (pairTimePhase ϑ P t z) * (cis (pairPositionPhase ϑ P x z) * f z)
    ∂phaseTwo.prod volume

private theorem cis_sum (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- At fixed spatial total, the full two-position Fourier phase is the relative
phase times a constant in the radial and angular variables. -/
theorem relativePairPosition_fourier (ϑ : Cutoff) (P : Space3) (f : Angle × ℝ → ℂ)
    (t : ℝ) (x₀ x₁ : Space3) :
    (∫ z : Angle × ℝ,
      cis (-(t * (momentumAt ϑ P z.2).1)) *
        (cis ((2 * Real.pi) *
          (⟪boostedRestPair (momentumAt ϑ P z.2) z.1 0, x₀⟫_ℝ +
           ⟪boostedRestPair (momentumAt ϑ P z.2) z.1 1, x₁⟫_ℝ)) * f z)
      ∂phaseTwo.prod volume) =
      cis ((2 * Real.pi) * ⟪P, x₁⟫_ℝ) * relativePairPosition ϑ P f t (x₀ - x₁) := by
  rw [relativePairPosition, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  let p := boostedRestPair (momentumAt ϑ P z.2) z.1
  have hp : p 0 + p 1 = P := by
    have h := total_boostedRestPair (momentumAt ϑ P z.2)
      (momentumAt_future ϑ P z.2) z.1
    simpa only [p, total, Fin.sum_univ_two, nullVec, Prod.snd_add] using (show (total p).2 = P from congrArg Prod.snd h)
  have hphase : (2 * Real.pi) * (⟪p 0, x₀⟫_ℝ + ⟪p 1, x₁⟫_ℝ) =
      (2 * Real.pi) * ⟪P, x₁⟫_ℝ + pairPositionPhase ϑ P (x₀ - x₁) z := by
    have hinner : ⟪P, x₁⟫_ℝ = ⟪p 0, x₁⟫_ℝ + ⟪p 1, x₁⟫_ℝ := by
      rw [← hp, inner_add_left]
    change (2 * Real.pi) * (_ + _) =
      (2 * Real.pi) * ⟪P, x₁⟫_ℝ + (2 * Real.pi) * ⟪p 0, x₀ - x₁⟫_ℝ
    rw [hinner, inner_sub_right]
    ring
  change cis (pairTimePhase ϑ P t z) *
      (cis ((2 * Real.pi) * (⟪p 0, x₀⟫_ℝ + ⟪p 1, x₁⟫_ℝ)) * f z) =
    cis ((2 * Real.pi) * ⟪P, x₁⟫_ℝ) *
      (cis (pairTimePhase ϑ P t z) * (cis (pairPositionPhase ϑ P (x₀ - x₁) z) * f z))
  rw [hphase, cis_sum]
  ring

private theorem strongMeasurable_relativePairPosition (ϑ : Cutoff) (P : Space3)
    {f : Angle × ℝ → ℂ} (hf : Integrable f (phaseTwo.prod volume)) (t : ℝ) :
    AEStronglyMeasurable (relativePairPosition ϑ P f t) volume := by
  have htime := measurable_cis ((measurable_pairTimePhase ϑ P t).comp
    (measurable_snd : Measurable (Prod.snd : Space3 × (Angle × ℝ) → Angle × ℝ)))
  have hposition := measurable_cis (measurable_pairPositionPhase ϑ P)
  have hinput := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Space3)))
  exact (htime.aestronglyMeasurable.mul
    (hposition.aestronglyMeasurable.mul hinput)).integral_prod_right'

theorem relativePairPosition_tendsto (ϑ : Cutoff) (P : Space3)
    {f : Angle × ℝ → ℂ} (hf : Integrable f (phaseTwo.prod volume)) (x : Space3) :
    Tendsto (fun t => relativePairPosition ϑ P f t x) (cocompact ℝ) (𝓝 0) :=
  tendsto_radial_product_oscillation phaseTwo ϑ P
    (integrable_cis_mul ((measurable_pairPositionPhase ϑ P).comp
      (measurable_const.prodMk measurable_id)) hf)

private theorem relativePairPosition_norm_le (ϑ : Cutoff) (P : Space3)
    {f : Angle × ℝ → ℂ} (hf : Integrable f (phaseTwo.prod volume)) (t : ℝ) (x : Space3) :
    ‖relativePairPosition ϑ P f t x‖ ≤ ∫ z, ‖f z‖ ∂phaseTwo.prod volume := by
  apply norm_integral_le_of_norm_le hf.norm
  exact Eventually.of_forall fun z => by simp only [norm_mul,
    show ∀ v : ℝ, ‖cis v‖ = 1 from Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]

/-- The exact position bump applied to the relative Fourier integral
converges strongly to zero in position (L²) at both free ends.
The length scale is fixed and nonzero. -/
theorem relativePairPosition_bump_normSq_tendsto
    (g : Canonical.RadialDelay.Bump) (ϑ : Cutoff) (P : Space3)
    {scale : ℝ} (hscale : scale ≠ 0)
    {f : Angle × ℝ → ℂ} (hf : Integrable f (phaseTwo.prod volume)) :
    Tendsto (fun t => ∫ x : Space3,
      ‖(g.g (scale • x) : ℂ) * relativePairPosition ϑ P f t x‖ ^ 2)
      (cocompact ℝ) (𝓝 0) := by
  let C := ∫ z, ‖f z‖ ∂phaseTwo.prod volume
  let b (x : Space3) : ℂ := g.g (scale • x)
  have hcont : Continuous b := Complex.continuous_ofReal.comp
    (g.g.continuous.comp (continuous_const_smul scale))
  have hbound : Integrable (fun x => ‖b x‖ ^ 2 * C ^ 2) := by
    have h := ((g.g.memLp 2 volume).integrable_norm_pow (by norm_num)).comp_smul hscale
    simpa only [b, Complex.norm_real] using h.mul_const (C ^ 2)
  have hz : (∫ _ : Space3, (0 : ℝ)) = 0 := integral_zero _ _
  let _ : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  rw [← hz]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖b x‖ ^ 2 * C ^ 2)
    (Eventually.of_forall fun t => (hcont.aestronglyMeasurable.mul
      (strongMeasurable_relativePairPosition ϑ P hf t)).norm.pow 2) ?_ hbound ?_
  · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (relativePairPosition_norm_le ϑ P hf t x) 2) (sq_nonneg _)
  · refine Eventually.of_forall fun x => ?_
    simpa only [mul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((tendsto_const_nhds (x := b x)).mul (relativePairPosition_tendsto ϑ P hf x)).norm.pow 2


end QG.Scalar.Scattering
