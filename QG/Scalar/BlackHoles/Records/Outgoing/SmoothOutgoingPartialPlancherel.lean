import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingLegCoordinates
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCollarFourier
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCollarTail
import QG.Scalar.Scattering.Delay.DelayFourierLp

/-! Partial Plancherel on the actual eight-leg coordinates, with the
normalization and the measured radial event of ReferenceShell. -/

noncomputable section

set_option maxHeartbeats 1500000

open Filter MeasureTheory Set
open scoped ENNReal BigOperators FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH QG.Canonical
open QG.Canonical.RadialDelay (Position)
open QG.Scalar.Scattering (fourierInv_Lp_ae)
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private splitCoordinates shell_inner shell_integral from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCollarFourier

private theorem splice_inner (i : Fin 8) (p y : Space3 × Shell 7) :
    (∑ j, ⟪splice i p j, splice i y j⟫_ℝ) =
      ⟪p.1,y.1⟫_ℝ + ∑ j, ⟪p.2 j,y.2 j⟫_ℝ := by
  rw [Fin.sum_univ_succAbove _ i]
  simp

private theorem compact_domination {f : Shell 8 → ℂ} (hc : Continuous f)
    (hf : HasCompactSupport f) :
    ∃ R > 0, ∃ M ≥ 0, ∀ p, ‖f p‖ ≤ (Metric.closedBall (0 : Shell 8) R).indicator
      (fun _ => M) p := by
  obtain ⟨R, hR, hb⟩ := hf.isBounded.exists_pos_norm_le
  obtain ⟨M, hM⟩ := (hf.bddAbove_image hc.norm.continuousOn)
  refine ⟨R, hR, max M 0, le_max_right _ _, fun p => ?_⟩
  by_cases hp : p ∈ tsupport f
  · rw [indicator_of_mem (by simpa using hb p hp)]
    exact (hM (mem_image_of_mem _ hp)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]
    exact indicator_nonneg (fun _ _ => le_max_right _ _) _

private theorem partial_continuous (c : Constants) (i : Fin 8) {f : Shell 8 → ℂ}
    (hc : Continuous f) (hf : HasCompactSupport f) :
    Continuous (fun xq : Space3 × Shell 7 => partialWave c i f xq.1 xq.2) := by
  obtain ⟨R, _, M, hM, hdom⟩ := compact_domination hc hf
  let K := Metric.closedBall (0 : Space3) R
  let A (xq : Space3 × Shell 7) (k : Space3) :=
    cis (c.length * ⟪k,xq.1⟫_ℝ) * f (splice i (k, xq.2))
  have hA : Continuous (fun t : (Space3 × Shell 7) × Space3 => A t.1 t.2) := by
    unfold A cis
    fun_prop (disch := exact splice_continuous i)
  apply continuous_of_dominated (F := A) (bound := K.indicator fun _ => M)
  · intro xq
    exact (hA.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro xq
    filter_upwards with k
    rw [show ‖A xq k‖ = ‖f (splice i (k, xq.2))‖ by
      simp only [A, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]]
    refine (hdom _).trans ?_
    by_cases hk : k ∈ K
    · rw [indicator_of_mem hk]
      by_cases h : splice i (k, xq.2) ∈ Metric.closedBall (0 : Shell 8) R
      · rw [indicator_of_mem h]
      · simpa [indicator_of_notMem h] using hM
    · have hh : splice i (k, xq.2) ∉ Metric.closedBall (0 : Shell 8) R := by
        intro hp
        apply hk
        rw [Metric.mem_closedBall, dist_zero_right] at hp ⊢
        simpa only [splice_same] using (norm_le_pi_norm _ i).trans hp
      simp [indicator_of_notMem hh, indicator_of_notMem hk]
  · exact (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  · filter_upwards with k
    have hmap : Continuous (fun xq : Space3 × Shell 7 => (xq, k)) :=
      continuous_id.prodMk continuous_const
    change Continuous ((fun t : (Space3 × Shell 7) × Space3 => A t.1 t.2) ∘
      (fun xq : Space3 × Shell 7 => (xq, k)))
    exact hA.comp hmap

private theorem partial_compact (c : Constants) (i : Fin 8) (x : Space3) {f : Shell 8 → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (partialWave c i f x) := by
  let proj : Shell 8 → Shell 7 := fun p => p ∘ i.succAbove
  have hproj : Continuous proj := continuous_pi fun j => continuous_apply (i.succAbove j)
  refine HasCompactSupport.intro (hf.image hproj) fun q hq => ?_
  apply integral_eq_zero_of_ae
  filter_upwards with k
  have hzero : f (splice i (k,q)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hp
    exact hq ⟨_, hp, by funext j; simp [proj]⟩
  simp [hzero]

private theorem l2_sq {V : Type*} [MeasurableSpace V] {μ : Measure V}
    {f : V → ℂ} (h : MemLp f 2 μ) :
    ‖h.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, ← lpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    h.aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem scaled_inverse_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {u : V → ℂ}
    (h₁ : Integrable u) (h₂ : MemLp u 2 volume) {r : ℝ} (hr : 0 < r) :
    (∫⁻ y, ENNReal.ofReal (‖(𝓕⁻ u) (r • y)‖ ^ 2)) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ V)⁻¹) *
        ∫⁻ p, ENNReal.ofReal (‖u p‖ ^ 2) := by
  let U : Lp ℂ 2 (volume : Measure V) := 𝓕⁻ h₂.toLp
  have hU : MemLp (𝓕⁻ u) 2 volume := (Lp.memLp U).ae_eq (fourierInv_Lp_ae h₁ h₂)
  have hUI : Integrable (fun y => ‖(𝓕⁻ u) y‖ ^ 2) := hU.integrable_norm_pow (by norm_num)
  have huI : Integrable (fun y => ‖u y‖ ^ 2) := h₂.integrable_norm_pow (by norm_num)
  have hscaled := hUI.comp_smul hr.ne'
  let F : V → ℝ := fun y => ‖(𝓕⁻ u) y‖ ^ 2
  have he : (∫ y, F (r • y)) = (r ^ Module.finrank ℝ V)⁻¹ * ∫ y, F y :=
    Measure.integral_comp_smul_of_nonneg (volume : Measure V) F r (hR := hr.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hscaled (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal huI (ae_of_all _ fun _ => sq_nonneg _)]
  change ENNReal.ofReal (∫ y, F (r • y)) = _
  rw [he, ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal _ * ENNReal.ofReal (∫ y, ‖(𝓕⁻ u) y‖ ^ 2) = _
  congr 1
  have hnorm : ‖U‖ = ‖h₂.toLp u‖ :=
    (Lp.fourierTransformₗᵢ V ℂ).symm.norm_map _
  have hnormU := l2_sq (Lp.memLp U)
  rw [Lp.toLp_coeFn] at hnormU
  rw [← l2_sq h₂, ← hnorm, hnormU]
  congr 1
  apply integral_congr_ae
  filter_upwards [fourierInv_Lp_ae h₁ h₂] with p hp
  rw [hp]

private def place (i : Fin 8) : Space3 × Position 7 ≃ᵐ Shell 8 :=
  ((MeasurableEquiv.refl Space3).prodCongr (splitCoordinates 7)).trans (splice i)

private theorem place_preserving (i : Fin 8) :
    MeasurePreserving (place i) ((volume : Measure Space3).prod volume) volume :=
  (splice_preserving i).comp ((MeasurePreserving.id volume).prod (toShell_preserving 7))

private theorem original_position_partial (c : Constants) (b : Radius) (i : Fin 8)
    {g : Shell 8 → ℝ} (hc : Continuous (ReferenceShell.coefficient c b g))
    (hf : HasCompactSupport (ReferenceShell.coefficient c b g)) (x : Space3) (y : Position 7) :
    let r := c.length / (2 * Real.pi)
    let u := fun q : Position 7 => partialWave c i (ReferenceShell.coefficient c b g) x (toShell q)
    ReferenceShell.position c b g (place i (x,y)) = (r ^ 12 : ℝ) * (𝓕⁻ u) (r • y) := by
  dsimp only
  let f := ReferenceShell.coefficient c b g
  let r : ℝ := c.length / (2 * Real.pi)
  have hr' : 2 * Real.pi * r = c.length := by dsimp [r]; field_simp [Real.pi_ne_zero]
  unfold ReferenceShell.position
  rw [Real.fourierInv_eq']
  congr 1
  let integrand (k : Space3 × Position 7) :=
    cis (c.length * ∑ j, ⟪place i k j, place i (x,y) j⟫_ℝ) * f (place i k)
  rw [← (place_preserving i).integral_comp' (fun p =>
    cis (c.length * ∑ j, ⟪p j, place i (x,y) j⟫_ℝ) * f p)]
  change (∫ k, integrand k ∂(volume.prod volume)) = _
  have hInt : Integrable integrand (volume.prod volume) := by
    have hphase : AEStronglyMeasurable (fun k : Space3 × Position 7 =>
        cis (c.length * ∑ j, ⟪place i k j, place i (x,y) j⟫_ℝ)) (volume.prod volume) := by
      apply Measurable.aestronglyMeasurable
      unfold cis
      fun_prop (disch := exact (place i).measurable)
    have h := (place_preserving i).integrable_comp_of_integrable
      (hc.integrable_of_hasCompactSupport hf)
    apply h.mono (hphase.mul h.aestronglyMeasurable)
    filter_upwards with k
    change ‖integrand k‖ ≤ ‖f (place i k)‖
    simp only [integrand, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]
  rw [integral_prod_symm _ hInt]
  apply integral_congr_ae
  filter_upwards with q
  have harg : 2 * Real.pi * ⟪q, r • y⟫_ℝ = c.length * ⟪q,y⟫_ℝ := by
    rw [real_inner_smul_right, ← mul_assoc, hr']
  rw [harg, smul_eq_mul, partialWave, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  change cis (c.length * ∑ j, ⟪splice i (k,toShell q) j, splice i (x,toShell y) j⟫_ℝ) *
      f (splice i (k,toShell q)) =
    Complex.exp (↑(c.length * ⟪q,y⟫_ℝ) * Complex.I) *
      (cis (c.length * ⟪k,x⟫_ℝ) * f (splice i (k,toShell q)))
  rw [splice_inner, ← shell_inner, mul_add, cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [mul_comm Complex.I (↑(c.length * ⟪q,y⟫_ℝ) : ℂ), cis]
  ring

/-- One-leg mass at the canonical placement equals the squared measured-leg
transform integrated over untransformed spectator momenta. -/
theorem oneLegTail_eq_partial (c : Constants) (b : Radius) (i : Fin 8) (m η : ℝ)
    {g : Shell 8 → ℝ} (hc : Continuous (ReferenceShell.coefficient c b g))
    (hf : HasCompactSupport (ReferenceShell.coefficient c b g)) :
    oneLegTail c b m η g i =
      ENNReal.ofReal ((c.length / (2 * Real.pi)) ^ 3) *
      ∫⁻ x in {x : Space3 | η ≤ |‖x‖ / m - b.b|},
        ∫⁻ q, ENNReal.ofReal (‖partialWave c i (ReferenceShell.coefficient c b g) x q‖ ^ 2) := by
  let S : Set Space3 := {x | η ≤ |‖x‖ / m - b.b|}
  let f := ReferenceShell.coefficient c b g
  let r : ℝ := c.length / (2 * Real.pi)
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)) (by positivity)
  have hS : MeasurableSet S := (isClosed_le continuous_const (by fun_prop)).measurableSet
  let T : Set (Shell 8) := {y | η ≤ |‖y i‖ / m - b.b|}
  have hT : MeasurableSet T := (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hpre : place i ⁻¹' T = S ×ˢ (univ : Set (Position 7)) := by
    ext ⟨x,y⟩
    simp only [mem_prod, mem_univ, and_true]
    change (η ≤ |‖splice i (x, toShell y) i‖ / m - b.b|) ↔ (η ≤ |‖x‖ / m - b.b|)
    rw [splice_same]
  have hRest : MeasurePreserving (place i) (((volume : Measure Space3).restrict S).prod volume)
      ((volume : Measure (Shell 8)).restrict T) := by
    have h := (place_preserving i).restrict_preimage hT
    rw [hpre, ← Measure.restrict_prod_eq_prod_univ] at h
    exact h
  rw [oneLegTail, MeasurePreserving.lintegral_map_equiv _ (place i) hRest]
  let F (p : Space3 × Position 7) :=
    ENNReal.ofReal (‖ReferenceShell.position c b g (place i p)‖ ^ 2)
  have hF : Measurable F := by
    apply Measurable.ennreal_ofReal
    apply Measurable.pow_const
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.norm
    unfold ReferenceShell.position
    let A (p : Space3 × Position 7) (k : Shell 8) :=
      cis (c.length * ∑ j, ⟪k j, place i p j⟫_ℝ) * f k
    have hA : Measurable (Function.uncurry A) := by
      unfold A Function.uncurry cis
      fun_prop (disch := exact (place i).measurable)
    exact hA.stronglyMeasurable.integral_prod_right' |>.const_mul _
  rw [lintegral_prod F hF.aemeasurable]
  change _ = ENNReal.ofReal (r ^ 3) * ∫⁻ x in S, ∫⁻ q, ENNReal.ofReal (‖partialWave c i f x q‖ ^ 2)
  rw [← lintegral_const_mul']
  · apply lintegral_congr
    intro x
    let u := fun q : Position 7 => partialWave c i f x (toShell q)
    have hcmap : Continuous (fun q : Shell 7 => (x,q)) := continuous_const.prodMk continuous_id
    have hcont : Continuous (fun xq : Space3 × Shell 7 => partialWave c i f xq.1 xq.2) :=
      partial_continuous c i hc hf
    have hpc : Continuous (partialWave c i f x) := by
      change Continuous ((fun xq : Space3 × Shell 7 => partialWave c i f xq.1 xq.2) ∘
        (fun q : Shell 7 => (x,q)))
      exact hcont.comp hcmap
    have hpsc := partial_compact c i x hf
    have hin : Integrable u :=
      (toShell_preserving 7).integrable_comp_of_integrable (hpc.integrable_of_hasCompactSupport hpsc)
    have hLp : MemLp u 2 volume :=
      (hpc.memLp_of_hasCompactSupport hpsc).comp_measurePreserving (toShell_preserving 7)
    have hpoint (y : Position 7) : F (x,y) = ENNReal.ofReal (r ^ 24) *
        ENNReal.ofReal (‖(𝓕⁻ u) (r • y)‖ ^ 2) := by
      change ENNReal.ofReal (‖ReferenceShell.position c b g (place i (x,y))‖ ^ 2) = _
      rw [original_position_partial c b i hc hf]
      change ENNReal.ofReal (‖((r ^ 12 : ℝ) : ℂ) * (𝓕⁻ u) (r • y)‖ ^ 2) = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr.le 12), mul_pow, ← pow_mul]
      exact ENNReal.ofReal_mul (pow_nonneg hr.le 24)
    simp_rw [hpoint]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, scaled_inverse_sq hin hLp hr,
      show Module.finrank ℝ (Position 7) = 21 by simp [Position, finrank_euclideanSpace, Axis],
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ r ^ 24)]
    have hpow : r ^ 24 * (r ^ 21)⁻¹ = r ^ 3 := by
      rw [show (24 : ℕ) = 3 + 21 by decide, pow_add, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]
    rw [hpow]
    congr 1
    let A (q : Shell 7) := ENNReal.ofReal (‖partialWave c i f x q‖ ^ 2)
    change (∫⁻ y : Position 7, A (splitCoordinates 7 y)) = ∫⁻ q : Shell 7, A q
    exact (MeasurePreserving.lintegral_map_equiv A (splitCoordinates 7) (toShell_preserving 7)).symm
  · exact ENNReal.ofReal_ne_top

end QG.Scalar.Records.SmoothOutgoingHard
