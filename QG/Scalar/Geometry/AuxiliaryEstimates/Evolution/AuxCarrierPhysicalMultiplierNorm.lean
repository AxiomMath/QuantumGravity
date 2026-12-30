import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConvolutionTame
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTimeBlock

/-! The zeroth-order cylindrical operator cost is the physical multiplier
supremum, including for the differentiated entries of the time block. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice

private local instance carrierPhysicalMultiplierPeriod : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
private local instance carrierPhysicalMultiplierSFinite : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance
private local instance carrierPhysicalMultiplierRightInvariant : phaseFrequencyMeasure.IsAddRightInvariant := by
  unfold phaseFrequencyMeasure
  infer_instance

open private cylinderCut_norm_apply from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTimeBlock
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private modeConjugateSymmetric_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality
open private carrierCutJetDensity_norm_le measurable_cylinderL2_density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierProductLimit
open private mode_memLp_of_modeSourceNorm_zero_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval

private theorem cutDensity_modeSourceNorm_finite (n : ℕ) (v : CylinderL2) :
    modeSourceNorm 0 1 (carrierCutJetDensity n v) < ∞ ∧ modeSourceNorm 0 2 (carrierCutJetDensity n v) < ∞ := by
  let I : Fin 0 → Option Index := fun _ => none
  have h := carrierCutJet_sourcePrices_finite n v 1 0 I
  have hEq : cylinderEnvelopeDifferentiated 1 I (carrierCutJetDensity n v) = carrierCutJetDensity n v := by
    funext l ξ
    simp only [cylinderEnvelopeDifferentiated, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  simpa only [hEq] using h

private theorem cutProduct_norm_le_physicalSup (n : ℕ) (a v : CylinderL2) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n a (l,ξ)) t x).re‖ ≤ B)
    (har : ModeConjugateSymmetric (fun l ξ => a (l,ξ))) :
    eLpNorm (fun p : PhaseFrequency =>
      normalizedModeProduct (carrierCutJetDensity n a) (carrierCutJetDensity n v) p.1 p.2)
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal B * ‖v‖ₑ := by
  let J := carrierCutJetModes n
  let A := carrierCutJetDensity n a
  let V := carrierCutJetDensity n v
  have hA := cutDensity_modeSourceNorm_finite n a
  have hV := cutDensity_modeSourceNorm_finite n v
  have hAm := carrierCutJetDensity_measurable n a
  have hVm := carrierCutJetDensity_measurable n v
  have hAs := carrierCutJetDensity_support n a
  have hVs := carrierCutJetDensity_support n v
  have hAi (l : ℤ) (_ : l ∈ J) : Integrable (A l) volume :=
    memLp_one_iff_integrable.mp (mode_memLp_of_modeSourceNorm_zero_lt_top 1 hA.1 l)
  have hVi (l : ℤ) (_ : l ∈ J) : Integrable (V l) volume :=
    memLp_one_iff_integrable.mp (mode_memLp_of_modeSourceNorm_zero_lt_top 1 hV.1 l)
  let F (p : CarrierPhase × Space3) := carrierPhaseReadout J A p.1 p.2
  let G (p : CarrierPhase × Space3) := carrierPhaseReadout J V p.1 p.2
  have hF : Continuous F := continuous_carrierPhaseReadout J A hAi
  have hG : Continuous G := continuous_carrierPhaseReadout J V hVi
  have hFourier := eLpNorm_carrierPhaseReadout_eq J V hVs hVm hVi
    (fun l _ => mode_memLp_of_modeSourceNorm_zero_lt_top 2 hV.2 l)
  have hPoint (p : CarrierPhase × Space3) : ‖F p‖ ≤ B := by
    obtain ⟨θ,x⟩ := p
    obtain ⟨t,rfl⟩ := (QuotientAddGroup.mk_surjective : Function.Surjective ((↑) : ℝ → CarrierPhase)) θ
    change ‖carrierPhaseReadout J A (t : CarrierPhase) x‖ ≤ B
    rw [carrierPhaseReadout_coe_eq_evalMode J A hAs,
      evalMode_eq_ofReal_re (carrierCutJetDensity_reality n a har) t x, Complex.norm_real,
      evalMode_congr_ae 0 t x (cylinder_ae_section (carrierCutJetDensity_ae n a))]
    exact ha t x
  rw [eLpNorm_normalizedModeProduct_eq_carrierPhaseReadout_mul J J hAs hVs hAm hVm hA.1 hV.1 hV.2]
  have hPrice : eLpNorm (F * G) 2 (carrierPhaseProbability.prod volume) ≤
      eLpNorm (B • G) 2 (carrierPhaseProbability.prod volume) := by
    apply eLpNorm_mono (hF.mul hG).aestronglyMeasurable
    intro p
    simp only [Pi.mul_apply, Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hPoint p) (norm_nonneg _)
  have hVnorm : eLpNorm (fun p : PhaseFrequency => V p.1 p.2) 2 phaseFrequencyMeasure ≤ ‖v‖ₑ := by
    rw [Lp.enorm_def]
    exact eLpNorm_mono (measurable_from_prod_countable_right hVm).aestronglyMeasurable
      (carrierCutJetDensity_norm_le n v)
  refine hPrice.trans ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hB, hFourier]
  exact mul_le_mul_right hVnorm _

private theorem normalizedModeProduct_norm_le_physicalSup (a v : CylinderL2)
    (hA₁ : MemLp (⇑a) 1 phaseFrequencyMeasure)
    (hA₃ : eLpNorm (cylinderWeightedMode 3 (fun l ξ => a (l,ξ))) 2 phaseFrequencyMeasure < ∞)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ t x, ‖(evalMode 0 (fun l ξ => a (l,ξ)) t x).re‖ ≤ B)
    (har : ModeConjugateSymmetric (fun l ξ => a (l,ξ))) :
    eLpNorm (fun p : PhaseFrequency => normalizedModeProduct (fun l ξ => a (l,ξ)) (fun l ξ => v (l,ξ))
      p.1 p.2) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal B * ‖v‖ₑ := by
  let f (n : ℕ) (p : PhaseFrequency) := normalizedModeProduct (carrierCutJetDensity n a)
    (carrierCutJetDensity n v) p.1 p.2
  let g (p : PhaseFrequency) := normalizedModeProduct (fun l ξ => a (l,ξ)) (fun l ξ => v (l,ξ)) p.1 p.2
  have hb (η : ℝ) (hη : 0 < η) :
      eLpNorm g 2 phaseFrequencyMeasure ≤ ENNReal.ofReal (B + η) * ‖v‖ₑ := by
    have he : ∀ᶠ n : ℕ in atTop, eLpNorm (f n) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal (B + η) * ‖v‖ₑ := by
      filter_upwards [eventually_evalMode_cylinderCut_realSup_le a hA₁ hA₃ B η hη ha] with n hn
      exact cutProduct_norm_le_physicalSup n a v (by positivity) hn har
    exact Lp.eLpNorm_le_of_ae_tendsto he (fun n => (measurable_from_prod_countable_right
      (normalizedModeProduct_measurable (carrierCutJetDensity_measurable n a)
        (carrierCutJetDensity_measurable n v))).aestronglyMeasurable)
      ((measurable_from_prod_countable_right (normalizedModeProduct_measurable
        (measurable_cylinderL2_density a) (measurable_cylinderL2_density v))).aestronglyMeasurable)
      (ae_tendsto_normalizedModeProduct_carrierCutJetDensity a v hA₁)
  let C (η : ℝ) := ENNReal.ofReal (B + η) * ‖v‖ₑ
  have hC : Continuous C := (ENNReal.continuous_mul_const enorm_ne_top).comp
    (ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id))
  have hLim : Tendsto (fun n : ℕ => C (1 / ((n : ℝ) + 1))) atTop (𝓝 (C 0)) :=
    hC.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [C, g, add_zero] using le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    (Eventually.of_forall fun n => hb (1 / ((n : ℝ) + 1)) (by positivity))

/-- In the signed energy, cylindrical convolution costs the physical
readout supremum. The ordinary Fourier moment only justifies exhaustion
and contributes no constant. The tested rate may be any cylindrical L²
input, including an arbitrary high commuted rate. -/
theorem cylinderConvolution_norm_le_physicalSup (a : CylinderL1)
    (hA₃ : eLpNorm (cylinderWeightedMode 3 (fun l ξ => a (l,ξ))) 2 phaseFrequencyMeasure < ∞)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ t x, ‖(evalMode 0 (fun l ξ => a (l,ξ)) t x).re‖ ≤ B)
    (har : ModeConjugateSymmetric (fun l ξ => a (l,ξ))) :
    ‖cylinderConvolution a‖ ≤ ‖auxFourierNormalization‖⁻¹ * B := by
  let f (l : ℤ) (ξ : Space3) := a (l,ξ)
  have hfm (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable a).measurable.comp (measurable_const.prodMk measurable_id)
  have hA₂ : MemLp (⇑a) 2 phaseFrequencyMeasure := by
    refine (eLpNorm_mono (Lp.stronglyMeasurable a).aestronglyMeasurable ?_).trans_lt hA₃
    intro p
    change ‖a p‖ ≤ ‖((1 + (p.1 : ℝ)^2 + ‖p.2‖^2)^3 : ℝ) * (a p : ℂ)‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg ‖p.2‖]))
  let A := hA₂.toLp (⇑a)
  have hAe : ⇑A =ᵐ[phaseFrequencyMeasure] ⇑a := hA₂.coeFn_toLp
  have h₁ : MemLp (⇑A) 1 phaseFrequencyMeasure := (Lp.memLp a).ae_eq hAe.symm
  have h₃ : eLpNorm (cylinderWeightedMode 3 (fun l ξ => A (l,ξ))) 2 phaseFrequencyMeasure < ∞ :=
    (eLpNorm_congr_ae (hAe.mono fun p hp => by simp only [cylinderWeightedMode, hp])).trans_lt hA₃
  have hSup t x : ‖(evalMode 0 (fun l ξ => A (l,ξ)) t x).re‖ ≤ B := by
    rw [evalMode_congr_ae 0 t x (cylinder_ae_section hAe)]
    exact ha t x
  have hReal := modeConjugateSymmetric_congr (cylinder_ae_section hAe) har
  let N : ℂ := auxFourierNormalization
  have hN : ‖N‖ₑ ≠ 0 := enorm_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _).ne')
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hT := normalizedModeProduct_norm_le_physicalSup A v h₁ h₃ hB hSup hReal
  have hRaw := cylinderConvolutionRaw_ae_modeProduct (f := fun l ξ => A (l,ξ)) (g := fun l ξ => v (l,ξ))
    (Lp.stronglyMeasurable A).measurable (Lp.stronglyMeasurable v).measurable h₁ (Lp.memLp v)
  have hConv := (cylinderConvolution_ae a v).trans
    (EventuallyEq.of_eq (convolution_congr (ContinuousLinearMap.mul ℂ ℂ) hAe.symm EventuallyEq.rfl))
  have hEq : (fun p : PhaseFrequency => normalizedModeProduct (fun l ξ => A (l,ξ)) (fun l ξ => v (l,ξ))
      p.1 p.2) =ᵐ[phaseFrequencyMeasure] fun p => N * cylinderConvolution a v p := by
    filter_upwards [hRaw, hConv] with p hR hC
    exact congrArg (N * ·) (hR.symm.trans hC.symm)
  rw [eLpNorm_congr_ae hEq, ← show N • (⇑(cylinderConvolution a v)) =
    (fun p => N * cylinderConvolution a v p) from rfl, eLpNorm_const_smul, ← Lp.enorm_def] at hT
  have h := mul_le_mul_right hT ‖N‖ₑ⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel hN enorm_ne_top, one_mul] at h
  have hFinite : ‖N‖ₑ⁻¹ * (ENNReal.ofReal B * ‖v‖ₑ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top)
  have hRealNorm := ENNReal.toReal_mono hFinite h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_inv, toReal_enorm, Complex.norm_real, N,
    ENNReal.toReal_ofReal hB, mul_assoc] using hRealNorm

/-- Compression on both sides keeps the same physical coefficient cost. -/
theorem cylinderTimePerturbation_norm_le_physicalSup (n : ℕ) (a : CylinderL1)
    (hA₃ : eLpNorm (cylinderWeightedMode 3 (fun l ξ => a (l,ξ))) 2 phaseFrequencyMeasure < ∞)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ t x, ‖(evalMode 0 (fun l ξ => a (l,ξ)) t x).re‖ ≤ B)
    (har : ModeConjugateSymmetric (fun l ξ => a (l,ξ))) :
    ‖cylinderTimePerturbation n a‖ ≤ ‖auxFourierNormalization‖⁻¹ * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖cylinderCut n (cylinderConvolution a (cylinderCut n v))‖ ≤ _
  exact (cylinderCut_norm_apply n _).trans (((cylinderConvolution a).le_opNorm _).trans
    (mul_le_mul (cylinderConvolution_norm_le_physicalSup a hA₃ hB ha har)
      (cylinderCut_norm_apply n v) (norm_nonneg _) (by positivity)))

end QG.Scalar.Geometry.AuxiliaryPrice
