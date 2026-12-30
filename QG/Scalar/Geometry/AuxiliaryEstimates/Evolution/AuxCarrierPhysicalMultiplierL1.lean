import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalMultiplierNorm
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderRealityOperators

/-! Physical operator bounds for every real cylindrical L¹ coefficient.
Frequency and magnitude truncations are used only for the proof. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderCutSet_neg_iff from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderRealityOperators
open private eventually_mem_cylinderCutSet from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutLimit
open private modeConjugateSymmetric_congr from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private cylinderWeightedMode_measurable_of_pair from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutReadoutTail
open private cylinderCut_norm_apply from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTimeBlock

private def cylinderL1Truncation (a : CylinderL1) (n : ℕ) : Set PhaseFrequency :=
  cylinderCutSet n ∩ {p | ‖a p‖ ≤ n}

private theorem cylinderL1Truncation_measurable (a : CylinderL1) (n : ℕ) :
    MeasurableSet (cylinderL1Truncation a n) :=
  (cylinderCutSet_measurable n).inter
    (measurableSet_le (Lp.stronglyMeasurable a).measurable.norm measurable_const)

private def cylinderL1Truncated (a : CylinderL1) (n : ℕ) : PhaseFrequency → ℂ :=
  (cylinderL1Truncation a n).indicator (⇑a)

private theorem cylinderL1Truncated_measurable (a : CylinderL1) (n : ℕ) :
    Measurable (cylinderL1Truncated a n) :=
  (Lp.stronglyMeasurable a).measurable.indicator (cylinderL1Truncation_measurable a n)

private theorem cylinderL1Truncated_memLp (a : CylinderL1) (n : ℕ) :
    MemLp (cylinderL1Truncated a n) 1 phaseFrequencyMeasure :=
  (Lp.memLp a).indicator (cylinderL1Truncation_measurable a n).nullMeasurableSet

private theorem cylinderL1Truncated_weighted_memLp (a : CylinderL1) (n : ℕ) :
    MemLp (cylinderWeightedMode 3 (fun l ξ => cylinderL1Truncated a n (l,ξ))) 2 phaseFrequencyMeasure := by
  let F := cylinderWeightedMode 3 (fun l ξ => cylinderL1Truncated a n (l,ξ))
  let W : ℝ := (1 + 2 * (n : ℝ)^2)^3
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hFm := cylinderWeightedMode_measurable_of_pair 3 (cylinderL1Truncated_measurable a n)
  apply (memLp_two_iff_integrable_sq_norm hFm.aestronglyMeasurable).mpr
  refine ((memLp_one_iff_integrable.mp (Lp.memLp a)).norm.const_mul (W^2 * n)).mono'
    (hFm.norm.pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖F p‖^2 ≤ W^2 * (n : ℝ) * ‖a p‖
  by_cases hp : p ∈ cylinderL1Truncation a n
  · obtain ⟨⟨hl,hξ⟩, ha⟩ := show p ∈ cylinderL1Truncation a n from hp
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    have hAbs : (p.1 : ℝ)^2 ≤ (n : ℝ)^2 :=
      by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (p.1 : ℝ)) hl 2
    have hξ' := pow_le_pow_left₀ (norm_nonneg _) hξ 2
    let w : ℝ := (1 + (p.1 : ℝ)^2 + ‖p.2‖^2)^3
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have hwW : w ≤ W := pow_le_pow_left₀ (by positivity) (by linarith) 3
    change ‖(w : ℂ) * cylinderL1Truncated a n p‖^2 ≤ _
    rw [cylinderL1Truncated, Set.indicator_of_mem hp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hw, mul_pow]
    have ha' : ‖a p‖^2 ≤ (n : ℝ) * ‖a p‖ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    exact (mul_le_mul (pow_le_pow_left₀ hw hwW 2) ha' (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  · change ‖(_ : ℂ) * cylinderL1Truncated a n p‖^2 ≤ _
    rw [cylinderL1Truncated, Set.indicator_of_notMem hp, mul_zero, norm_zero, zero_pow (by decide)]
    positivity

private theorem tendsto_cylinderL1Truncated (a : CylinderL1) :
    Tendsto (fun n => (cylinderL1Truncated_memLp a n).toLp _) atTop (𝓝 a) := by
  have hEq : (Lp.memLp a).toLp (⇑a) = a := Lp.toLp_coeFn a _
  suffices h : Tendsto (fun n => (cylinderL1Truncated_memLp a n).toLp _) atTop
      (𝓝 ((Lp.memLp a).toLp (⇑a))) by simpa only [hEq] using h
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (cylinderL1Truncated a)
    (cylinderL1Truncated_memLp a) (⇑a) (Lp.memLp a)).mpr
  let d (n : ℕ) := cylinderL1Truncated a n - ⇑a
  have hm (n : ℕ) : Measurable (d n) :=
    (cylinderL1Truncated_measurable a n).sub (Lp.stronglyMeasurable a).measurable
  change Tendsto (fun n => eLpNorm (d n) 1 phaseFrequencyMeasure) atTop (𝓝 0)
  simp_rw [show ∀ n, eLpNorm (d n) 1 phaseFrequencyMeasure =
    ∫⁻ p, ‖d n p‖ₑ ∂phaseFrequencyMeasure from
    fun n => eLpNorm_one_eq_lintegral_enorm (hm n).aestronglyMeasurable]
  have hfin : (∫⁻ p, ‖a p‖ₑ ∂phaseFrequencyMeasure) ≠ ∞ :=
    by
    rw [← eLpNorm_one_eq_lintegral_enorm (Lp.stronglyMeasurable a).aestronglyMeasurable]
    exact (Lp.memLp a).eLpNorm_ne_top
  have h := tendsto_lintegral_of_dominated_convergence (μ := phaseFrequencyMeasure)
    (f := fun _ => 0) (F := fun n p => ‖d n p‖ₑ) (fun p => ‖a p‖ₑ)
    (fun n => (hm n).enorm) (fun n => Eventually.of_forall fun p => by
      by_cases hp : p ∈ cylinderL1Truncation a n <;> simp [d, cylinderL1Truncated, hp])
    hfin (Eventually.of_forall fun p => by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖a p‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_cylinderCutSet p, eventually_ge_atTop N] with n hn hNn
      have hp : p ∈ cylinderL1Truncation a n := ⟨hn, hN.le.trans (by exact_mod_cast hNn)⟩
      simp [d, cylinderL1Truncated, hp])
  rw [lintegral_zero] at h
  exact h

private theorem cylinderL1Truncated_real (a : CylinderL1)
    (ha : ModeConjugateSymmetric (fun l ξ => a (l,ξ))) (n : ℕ) :
    ModeConjugateSymmetric (fun l ξ => (cylinderL1Truncated_memLp a n).toLp _ (l,ξ)) := by
  have hOriginal : (fun p : PhaseFrequency => a (-p)) =ᵐ[phaseFrequencyMeasure]
      fun p => star (a p) :=
    cylinder_ae_of_mode (fun l => (Lp.stronglyMeasurable a).measurable.comp
      (measurable_const.prodMk measurable_id) |>.comp measurable_neg)
      (fun l => Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable a).measurable.comp
        (measurable_const.prodMk measurable_id))) ha
  apply modeConjugateSymmetric_congr (cylinder_ae_section (MemLp.coeFn_toLp _))
  suffices h : (fun p : PhaseFrequency => cylinderL1Truncated a n (-p)) =ᵐ[phaseFrequencyMeasure]
      fun p => star (cylinderL1Truncated a n p) by
    exact cylinder_ae_section h
  filter_upwards [hOriginal] with p hp
  have hneg : -p ∈ cylinderL1Truncation a n ↔ p ∈ cylinderL1Truncation a n := by
    unfold cylinderL1Truncation
    simp only [Set.mem_inter_iff, cylinderCutSet_neg_iff, Set.mem_ofPred_eq, hp, norm_star]
  by_cases hm : p ∈ cylinderL1Truncation a n
  · simp only [cylinderL1Truncated, Set.indicator_of_mem hm, Set.indicator_of_mem (hneg.mpr hm), hp]
  · simp only [cylinderL1Truncated, Set.indicator_of_notMem hm,
      Set.indicator_of_notMem (mt hneg.mp hm), star_zero]

/-- The original realization on frequency L² has exactly the physical
supremum upper bound for a real integrable coefficient. -/
theorem cylinderConvolution_norm_le_physicalSup_L1 (a : CylinderL1)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ θ x, ‖(cylinderL1Readout 0 θ x a).re‖ ≤ B)
    (har : ModeConjugateSymmetric (fun l ξ => a (l,ξ))) :
    ‖cylinderConvolution a‖ ≤ ‖auxFourierNormalization‖⁻¹ * B := by
  let A (n : ℕ) := (cylinderL1Truncated_memLp a n).toLp _
  let f (n : ℕ) := ‖cylinderConvolution (A n)‖
  let g (n : ℕ) := ‖auxFourierNormalization‖⁻¹ *
    (B + ‖auxFourierNormalization‖ * ‖A n - a‖)
  have hA : Tendsto A atTop (𝓝 a) := tendsto_cylinderL1Truncated a
  have hf : Tendsto f atTop (𝓝 ‖cylinderConvolution a‖) :=
    (cylinderConvolution.continuous.continuousAt.tendsto.comp hA).norm
  have hg : Tendsto g atTop (𝓝 (‖auxFourierNormalization‖⁻¹ * B)) := by
    have h := (hA.sub (tendsto_const_nhds (x := a))).norm.const_mul ‖auxFourierNormalization‖
    simpa only [sub_self, norm_zero, mul_zero, add_zero] using
      ((tendsto_const_nhds (x := B)).add h).const_mul ‖auxFourierNormalization‖⁻¹
  apply le_of_tendsto_of_tendsto hf hg (.of_forall fun n => ?_)
  apply cylinderConvolution_norm_le_physicalSup (A n) ?_ (by positivity) ?_
    (cylinderL1Truncated_real a har n)
  · have he : cylinderWeightedMode 3 (fun l ξ => A n (l,ξ)) =ᵐ[phaseFrequencyMeasure]
        cylinderWeightedMode 3 (fun l ξ => cylinderL1Truncated a n (l,ξ)) :=
      (MemLp.coeFn_toLp (cylinderL1Truncated_memLp a n)).mono fun p hp => by
        simp only [cylinderWeightedMode, A, hp]
    exact (eLpNorm_congr_ae he).trans_lt (cylinderL1Truncated_weighted_memLp a n).eLpNorm_lt_top
  · intro θ x
    rw [← cylinderL1Readout_apply]
    let R := cylinderL1Readout 0 θ x
    have he : R (A n) = R a + R (A n - a) := by rw [map_sub]; abel
    change ‖(R (A n)).re‖ ≤ _
    rw [he, Complex.add_re]
    exact (norm_add_le _ _).trans (add_le_add (ha θ x)
      ((Complex.abs_re_le_norm _).trans (cylinderL1Readout_norm_le 0 θ x _)))

/-- The two-sided Fourier projection does not increase the physical cost. -/
theorem cylinderTimePerturbation_norm_le_physicalSup_L1 (n : ℕ) (a : CylinderL1)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ θ x, ‖(cylinderL1Readout 0 θ x a).re‖ ≤ B)
    (har : ModeConjugateSymmetric (fun l ξ => a (l,ξ))) :
    ‖cylinderTimePerturbation n a‖ ≤ ‖auxFourierNormalization‖⁻¹ * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖cylinderCut n (cylinderConvolution a (cylinderCut n v))‖ ≤ _
  exact (cylinderCut_norm_apply n _).trans (((cylinderConvolution a).le_opNorm _).trans
    (mul_le_mul (cylinderConvolution_norm_le_physicalSup_L1 a hB ha har)
      (cylinderCut_norm_apply n v) (norm_nonneg _) (by positivity)))

end QG.Scalar.Geometry.AuxiliaryPrice
