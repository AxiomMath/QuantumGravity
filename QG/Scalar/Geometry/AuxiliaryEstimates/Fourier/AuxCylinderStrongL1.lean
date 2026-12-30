import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWeightedConvergence
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution

/-! Uniform Fourier L¹ convergence on the counting-times-Lebesgue cylinder. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private harmonicLoss spatialLoss harmonicLoss_summable harmonicLoss_nonneg
  spatialLoss_memLp from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxDevelopedSourceBudget
open private weightedCut_enorm cutWeightBound from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private weightedCylinder_measurable weightedCylinder_sub from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWeightedConvergence

local notation "W" => fun v : CylinderL2 => cylinderWeightedMode 2 (fun l k => v (l,k))

private def inverseWeight (p : PhaseFrequency) : ℂ :=
  (((1 + (p.1 : ℝ)^2 + ‖p.2‖^2)^2)⁻¹ : ℝ)

private theorem inverseWeight_memLp : MemLp inverseWeight 2 phaseFrequencyMeasure := by
  have hm : Measurable inverseWeight := by
    unfold inverseWeight
    fun_prop
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by norm_num)).mp
  have hH₁ : Integrable harmonicLoss Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [Real.norm_of_nonneg, harmonicLoss_nonneg] using harmonicLoss_summable
  have hH : Integrable (fun l : ℤ => harmonicLoss l ^ 2) Measure.count := by
    apply hH₁.mono'
    · exact (measurable_of_countable _).aestronglyMeasurable
    · exact Eventually.of_forall fun l => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h : harmonicLoss l ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (l : ℝ)])
        nlinarith only [mul_nonneg (harmonicLoss_nonneg l) (sub_nonneg.mpr h)]
  have hS : Integrable (fun k : Space3 => spatialLoss k ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (integrable_norm_rpow_iff spatialLoss_memLp.aestronglyMeasurable (by norm_num) (by norm_num)).mpr
        spatialLoss_memLp
  have hProd := hH.mul_prod hS
  refine hProd.mono' (hm.norm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  change ‖‖inverseWeight p‖ ^ ((2 : ℝ≥0∞).toReal)‖ ≤ harmonicLoss p.1 ^ 2 * spatialLoss p.2 ^ 2
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), inverseWeight,
    Complex.norm_real, Real.norm_of_nonneg (by positivity :
      0 ≤ (((1 + (p.1 : ℝ)^2 + ‖p.2‖^2)^2)⁻¹ : ℝ)), harmonicLoss, spatialLoss]
  rw [← mul_pow, ← mul_inv]
  gcongr
  nlinarith only [sq_nonneg ((p.1 : ℝ)^2), sq_nonneg (‖p.2‖^2),
    mul_nonneg (sq_nonneg (p.1 : ℝ)) (sq_nonneg ‖p.2‖), sq_nonneg (p.1 : ℝ), sq_nonneg ‖p.2‖]

private theorem inverseWeight_mul_weighted (v : CylinderL2) (p : PhaseFrequency) :
    inverseWeight p * W v p = v p := by
  simp only [inverseWeight, cylinderWeightedMode]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

private theorem cylinderL1_le_low_high (k : ℕ) (v : CylinderL2) :
    let loss := inverseWeight_memLp.toLp inverseWeight
    eLpNorm (⇑v) 1 phaseFrequencyMeasure ≤
      (‖loss‖ₑ * ‖cutWeightBound 2 k‖ₑ) * ‖v‖ₑ +
        ‖loss - cylinderCut k loss‖ₑ * eLpNorm (W v) 2 phaseFrequencyMeasure := by
  intro loss
  let head := cylinderCut k v
  let tail := loss - cylinderCut k loss
  have hLoss : ⇑loss =ᵐ[phaseFrequencyMeasure] inverseWeight := inverseWeight_memLp.coeFn_toLp
  have hSplit : ⇑v =ᵐ[phaseFrequencyMeasure] ⇑loss * W head + ⇑tail * W v := by
    filter_upwards [hLoss, cylinderCut_ae k v, cylinderCut_ae k loss,
      Lp.coeFn_sub loss (cylinderCut k loss)] with p hl hv hc ht
    simp only [Pi.sub_apply] at ht
    change v p = loss p * W head p + tail p * W v p
    change tail p = _ at ht
    by_cases hp : p ∈ cylinderCutSet k
    · have hHead : W head p = W v p := by simp [head, cylinderWeightedMode, hv, hp]
      rw [ht, hc, indicator_of_mem hp, sub_self, zero_mul, add_zero, hl, hHead,
        inverseWeight_mul_weighted]
    · have hHead : W head p = 0 := by simp [head, cylinderWeightedMode, hv, hp]
      rw [ht, hc, indicator_of_notMem hp, sub_zero, hHead, mul_zero, zero_add, hl,
        inverseWeight_mul_weighted]
  let _ : ENNReal.HolderTriple 2 2 1 := by
    have h : Real.HolderTriple 2 2 1 := by rw [Real.holderTriple_iff]; norm_num
    simpa using h.ennrealOfReal
  have hProduct (a w : CylinderL2) :
      eLpNorm (⇑a * W w) 1 phaseFrequencyMeasure ≤ ‖a‖ₑ * eLpNorm (W w) 2 phaseFrequencyMeasure := by
    rw [Lp.enorm_def a]
    exact eLpNorm_smul_le_mul_eLpNorm (Lp.aestronglyMeasurable a)
      (weightedCylinder_measurable 2 w).aestronglyMeasurable
  rw [eLpNorm_congr_ae hSplit]
  refine (eLpNorm_add_le (by norm_num : 1 ≤ (1 : ℝ≥0∞))).trans ?_
  rw [mul_assoc]
  exact add_le_add ((hProduct loss head).trans (mul_le_mul_right (weightedCut_enorm 2 k v) _))
    (hProduct tail v)

private theorem cylinderL1_of_weighted (v : CylinderL2)
    (h : eLpNorm (W v) 2 phaseFrequencyMeasure < ∞) : MemLp (⇑v) 1 phaseFrequencyMeasure := by
  refine (cylinderL1_le_low_high 0 v).trans_lt ?_
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)
    enorm_lt_top, ENNReal.mul_lt_top enorm_lt_top h⟩

/-- Strong L² convergence and a uniform bound at weight exponent two give
uniform L¹ convergence of the original cylinder densities on the same dates. -/
theorem exists_cylinderL1_of_tendstoUniformlyOn {T : Set ℝ}
    {v : ℕ → ℝ → CylinderL2} {V : ℝ → CylinderL2}
    (hv : TendstoUniformlyOn v V atTop T) {A : ℝ≥0∞} (hA : A < ∞)
    (hHigh : ∀ᶠ n in atTop, ∀ t ∈ T, eLpNorm (W (v n t)) 2 phaseFrequencyMeasure ≤ A) :
    ∃ (v₁ : ℕ → ℝ → CylinderL1) (V₁ : ℝ → CylinderL1),
      (∀ᶠ n in atTop, ∀ t ∈ T, ⇑(v₁ n t) =ᵐ[phaseFrequencyMeasure] ⇑(v n t)) ∧
      (∀ t ∈ T, ⇑(V₁ t) =ᵐ[phaseFrequencyMeasure] ⇑(V t)) ∧
      TendstoUniformlyOn v₁ V₁ atTop T := by
  classical
  let lift (w : CylinderL2) : CylinderL1 :=
    if hw : MemLp (⇑w) 1 phaseFrequencyMeasure then hw.toLp _ else 0
  have hLift (w : CylinderL2) (hw : MemLp (⇑w) 1 phaseFrequencyMeasure) :
      ⇑(lift w) =ᵐ[phaseFrequencyMeasure] ⇑w := by simpa only [lift, dite_eq_left hw] using hw.coeFn_toLp
  have hV (t : ℝ) (ht : t ∈ T) : eLpNorm (W (V t)) 2 phaseFrequencyMeasure ≤ A :=
    cylinderWeightedNorm_le_of_tendsto 2 (hv.tendsto_at ht) (hHigh.mono fun _ hn => hn t ht)
  have hVL (t : ℝ) (ht : t ∈ T) := hLift (V t) (cylinderL1_of_weighted _ ((hV t ht).trans_lt hA))
  have hvL : ∀ᶠ n in atTop, ∀ t ∈ T, ⇑(lift (v n t)) =ᵐ[phaseFrequencyMeasure] ⇑(v n t) :=
    hHigh.mono fun n hn t ht => hLift (v n t) (cylinderL1_of_weighted _ ((hn t ht).trans_lt hA))
  refine ⟨fun n t => lift (v n t),fun t => lift (V t),hvL,hVL,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  let loss := inverseWeight_memLp.toLp inverseWeight
  let e := ENNReal.ofReal ε / 2
  have he : 0 < e := ENNReal.half_pos (ENNReal.ofReal_pos.mpr hε).ne'
  have hTail : Tendsto (fun k => ‖loss - cylinderCut k loss‖ₑ * (A + A)) atTop (𝓝 0) := by
    have hNorm : Tendsto (fun k => ‖loss - cylinderCut k loss‖) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (tendsto_cylinderCut loss) |>.congr' (Eventually.of_forall fun k => by
        rw [dist_comm, dist_eq_norm])
    have hEnorm : Tendsto (fun k => ‖loss - cylinderCut k loss‖ₑ) atTop (𝓝 0) := by
      simpa only [← ofReal_norm, ENNReal.ofReal_zero, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hNorm
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hEnorm
      (Or.inr (ENNReal.add_ne_top.mpr ⟨hA.ne,hA.ne⟩))
  obtain ⟨k,hk⟩ := (hTail.eventually_lt_const he).exists
  let C := ‖loss‖ₑ * ‖cutWeightBound 2 k‖ₑ
  have hC : C ≠ ∞ := ENNReal.mul_ne_top enorm_ne_top enorm_ne_top
  have hNear : ContinuousAt (fun x : ℝ => C * ENNReal.ofReal x) 0 :=
    (ENNReal.continuous_const_mul hC).continuousAt.comp ENNReal.continuous_ofReal.continuousAt
  obtain ⟨δ,hδ,hSmall⟩ := Metric.eventually_nhds_iff.mp
    (hNear.tendsto (Iio_mem_nhds (show C * ENNReal.ofReal 0 < e by simpa only [ENNReal.ofReal_zero, mul_zero] using he)))
  filter_upwards [hHigh,hvL,Metric.tendstoUniformlyOn_iff.mp hv δ hδ] with n hn hnL hClose t ht
  let d := v n t - V t
  have hd₀ : C * ‖d‖ₑ < e := by
    have h : dist ‖d‖ 0 < δ := by
      rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg d), ← dist_eq_norm, dist_comm]
      exact hClose t ht
    simpa only [ofReal_norm, mem_Iio] using hSmall h
  have hdH : eLpNorm (W d) 2 phaseFrequencyMeasure ≤ A + A := by
    rw [eLpNorm_congr_ae (weightedCylinder_sub 2 _ _)]
    exact (eLpNorm_sub_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))).trans (add_le_add (hn t ht) (hV t ht))
  have hL1 := (cylinderL1_le_low_high k d).trans_lt
    ((ENNReal.add_lt_add hd₀ ((mul_le_mul' le_rfl hdH).trans_lt hk)).trans_le
      (ENNReal.add_halves _).le)
  rw [dist_comm, dist_eq_norm]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  rw [ofReal_norm, Lp.enorm_def]
  refine (eLpNorm_congr_ae ?_).trans_lt hL1
  exact ((Lp.coeFn_sub _ _).trans ((hnL t ht).sub (hVL t ht))).trans (Lp.coeFn_sub _ _).symm

end QG.Scalar.Geometry.AuxiliaryPrice
