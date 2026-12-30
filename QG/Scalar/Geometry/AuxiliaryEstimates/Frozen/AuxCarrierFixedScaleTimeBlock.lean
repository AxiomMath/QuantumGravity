import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWaveBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTimeBlock

/-! Weighted inversion of the original compressed time matrix on one
low-order ball, with a separate high price for its coefficient. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRootWeight_nonneg carrierRootWeight_measurable carrierRootMode_two_mul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution

private def carrierRootCutSymbol (ε : ℝ) (d n : ℕ) : PhaseFrequency → ℂ :=
  (cylinderCutSet n).indicator fun p => ((carrierRootWeight ε p ^ d : ℝ) : ℂ)

private theorem carrierRootCutSymbol_measurable (ε : ℝ) (d n : ℕ) :
    Measurable (carrierRootCutSymbol ε d n) :=
  (Complex.continuous_ofReal.measurable.comp ((carrierRootWeight_measurable ε).pow_const d)).indicator
    (cylinderCutSet_measurable n)

private theorem carrierRootCutSymbol_bound (ε : ℝ) (d n : ℕ) (p : PhaseFrequency) :
    ‖carrierRootCutSymbol ε d n p‖ ≤ Real.sqrt (1 + (n : ℝ)^2 + ε^2 * (n : ℝ)^2)^d := by
  by_cases hp : p ∈ cylinderCutSet n
  · have hξ : ‖p.2‖ ≤ n := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2
    rw [carrierRootCutSymbol,Set.indicator_of_mem hp,Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (carrierRootWeight_nonneg ε p) _)]
    apply pow_le_pow_left₀ (carrierRootWeight_nonneg ε p) _ d
    apply Real.sqrt_le_sqrt
    have hl : (p.1 : ℝ)^2 ≤ (n : ℝ)^2 := sq_le_sq.mpr (by simpa using hp.1)
    exact add_le_add (add_le_add_right hl _) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hξ 2) (sq_nonneg _))
  · rw [carrierRootCutSymbol,Set.indicator_of_notMem hp,norm_zero]
    positivity

/-- The Fourier norm of derivative order (d) on a fixed projection,
including odd orders. -/
def cylinderCutRootWeight (ε : ℝ) (d n : ℕ) : CylinderL2 →L[ℂ] CylinderL2 :=
  cylinderMultiplier (carrierRootCutSymbol_measurable ε d n) (carrierRootCutSymbol_bound ε d n)

theorem enorm_cylinderCutRootWeight_eq_weight_cut (ε : ℝ) (d n : ℕ) (v : CylinderL2) :
    ‖cylinderCutRootWeight ε d n v‖ₑ =
      eLpNorm (carrierRootMode ε d (cylinderCut n v)) 2 phaseFrequencyMeasure := by
  rw [Lp.enorm_def]
  apply eLpNorm_congr_ae
  filter_upwards [cylinderMultiplier_ae (carrierRootCutSymbol_measurable ε d n)
    (carrierRootCutSymbol_bound ε d n) v, cylinderCut_ae n v] with p hW hp
  change (cylinderCutRootWeight ε d n v) p = _ at hW
  by_cases h : p ∈ cylinderCutSet n
  · simp only [hW,carrierRootMode,hp,carrierRootCutSymbol,Set.indicator_of_mem h]
  · simp only [hW,carrierRootMode,hp,carrierRootCutSymbol,Set.indicator_of_notMem h,mul_zero,zero_mul]

private theorem enorm_cylinderCutRootWeight_le (ε : ℝ) (d n : ℕ) (v : CylinderL2) :
    ‖cylinderCutRootWeight ε d n v‖ₑ ≤ eLpNorm (carrierRootMode ε d v) 2 phaseFrequencyMeasure := by
  rw [enorm_cylinderCutRootWeight_eq_weight_cut]
  apply eLpNorm_mono_ae (carrierRootMode_measurable ε d
    (Lp.stronglyMeasurable (cylinderCut n v)).measurable).aestronglyMeasurable
  filter_upwards [cylinderCut_ae n v] with p hp
  by_cases h : p ∈ cylinderCutSet n
  · simp only [carrierRootMode,hp,Set.indicator_of_mem h,le_refl]
  · simp only [carrierRootMode,hp,Set.indicator_of_notMem h,mul_zero,norm_zero]
    exact norm_nonneg _

set_option maxHeartbeats 1800000 in
/-- The small unweighted mass coefficient can be absorbed at every
order. The term involving the high coefficient price uses only
the unweighted Fourier L¹ price of the actual velocity derivative. -/
theorem exists_cylinderTimeBlock_inverse_fixed_scale_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (n : ℕ) (a : CylinderL1), ‖a‖ ≤ 1/4 →
    ∀ (g : CylinderL2) {D H L : ℝ}, 0 ≤ D → 0 ≤ H → 0 ≤ L →
    let v := Ring.inverse (cylinderTimeBlock n a) (cylinderCut n g)
    eLpNorm (carrierRootMode ε d g) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal D →
    eLpNorm (carrierRootMode ε d a) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal H →
    eLpNorm v 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L →
    eLpNorm (carrierRootMode ε d v) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal (2 * (D + C * L * H)) := by
  obtain ⟨K,_,hK,hConv⟩ := exists_carrierRootMode_convolutionRaw_one_sided d
  refine ⟨K.toReal,ENNReal.toReal_nonneg,?_⟩
  intro ε n a ha g D H L hD hH hL v hHighG hHighA hLowV
  let W := cylinderCutRootWeight ε d n
  let J := cylinderCut n
  let f := cylinderConvolution a v
  have ha₁ : ‖a‖ < 1 := ha.trans_lt (by norm_num)
  have hV : J v = v ∧ cylinderTimeBlock n a v = J g :=
    cylinderTimeBlock_inverse_projected n a ha₁ g
  have hJ : cylinderCut n v = v := hV.1
  have hEq : v + J f = J g := by
    simpa only [cylinderTimeBlock_apply,hJ] using hV.2
  have hw (x : CylinderL2) : ‖W x‖ₑ ≤ eLpNorm (carrierRootMode ε d x) 2 phaseFrequencyMeasure :=
    enorm_cylinderCutRootWeight_le ε d n x
  have hWcut (x : CylinderL2) : ‖W (J x)‖ₑ = ‖W x‖ₑ := by
    rw [enorm_cylinderCutRootWeight_eq_weight_cut, enorm_cylinderCutRootWeight_eq_weight_cut]
    rw [show J (J x) = J x from cylinderCut_idem n x]
  have hWF : ‖W f‖ₑ ≤ ENNReal.ofReal (‖a‖ * (2*‖W v‖) + K.toReal * L * H) := by
    have he : eLpNorm (carrierRootMode ε d f) 2 phaseFrequencyMeasure =
        eLpNorm (carrierRootMode ε d (cylinderConvolutionRaw a v)) 2 phaseFrequencyMeasure := by
      apply eLpNorm_congr_ae
      filter_upwards [cylinderConvolution_ae a v] with p hp
      simp only [carrierRootMode, f, hp]
    have hA : eLpNorm a 1 phaseFrequencyMeasure = ENNReal.ofReal ‖a‖ := by
      rw [ofReal_norm,Lp.enorm_def]
    have hv : eLpNorm (carrierRootMode ε d v) 2 phaseFrequencyMeasure = ENNReal.ofReal ‖W v‖ := by
      rw [ofReal_norm,enorm_cylinderCutRootWeight_eq_weight_cut,hV.1]
    refine (hw f).trans (he ▸ ?_)
    apply (hConv ε (Lp.stronglyMeasurable a).measurable (Lp.stronglyMeasurable v).measurable).trans
    rw [hA,hv]
    refine (add_le_add le_rfl (mul_le_mul_right (mul_le_mul' hLowV hHighA) _)).trans_eq ?_
    have hFirst : ENNReal.ofReal (2*(‖a‖*‖W v‖)) =
        2 * (ENNReal.ofReal ‖a‖ * ENNReal.ofReal ‖W v‖) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul (norm_nonneg _)]
    have hSecond : ENNReal.ofReal ((K.toReal*L)*H) =
        K * (ENNReal.ofReal L * ENNReal.ofReal H) := by
      rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hL),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hK.ne,mul_assoc]
    rw [← hFirst,← hSecond,← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hTri : ‖W v‖ ≤ ‖W (J g)‖ + ‖W (J f)‖ := by
    have h := congrArg W (eq_sub_of_add_eq hEq)
    rw [map_sub] at h
    rw [h]
    exact norm_sub_le _ _
  have hWG : ‖W (J g)‖ ≤ D := ENNReal.ofReal_le_ofReal_iff hD |>.mp (by
    rw [ofReal_norm,hWcut]
    exact (hw g).trans hHighG)
  have hWF' : ‖W (J f)‖ ≤ ‖a‖ * (2*‖W v‖) + K.toReal * L * H :=
    ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp (by rw [ofReal_norm,hWcut]; exact hWF)
  rw [← hV.1,← enorm_cylinderCutRootWeight_eq_weight_cut,← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  have hAbsorb := mul_le_mul_of_nonneg_right ha (show 0 ≤ 2*‖W v‖ by positivity)
  linarith only [hTri,hWG,hWF',hAbsorb]

end QG.Scalar.Geometry.AuxiliaryPrice
