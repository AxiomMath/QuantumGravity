import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleDerivative
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderStrongL1

/-! Ordinary weighted Fourier (L²) prices control the two low
Fourier (L¹) multipliers in the fixed-scale commuted energy. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private inverseWeight inverseWeight_memLp from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderStrongL1
open private carrierRootMode_two_mul from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution

/-- The inverse order-four weight is square integrable for counting
measure times spatial frequency Lebesgue measure. -/
theorem exists_carrierRootMode_one_le_two :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (d : ℕ) (f : PhaseFrequency → ℂ),
      Measurable f →
      eLpNorm (carrierRootMode 1 d f) 1 phaseFrequencyMeasure ≤
        K * eLpNorm (carrierRootMode 1 (d + 4) f) 2 phaseFrequencyMeasure := by
  refine ⟨eLpNorm inverseWeight 2 phaseFrequencyMeasure, inverseWeight_memLp.eLpNorm_lt_top, ?_⟩
  intro d f hf
  let _ : ENNReal.HolderTriple 2 2 1 := by
    have h : Real.HolderTriple 2 2 1 := by rw [Real.holderTriple_iff]; norm_num
    simpa using h.ennrealOfReal
  have hId : inverseWeight * carrierRootMode 1 (d+4) f = carrierRootMode 1 d f := by
    funext p
    change inverseWeight p * carrierRootMode 1 (d+4) f p = _
    have h : (carrierRootWeight 1 p)^4 = (1+(p.1 : ℝ)^2+‖p.2‖^2)^2 := by
      change (Real.sqrt (1+(p.1 : ℝ)^2+(1 : ℝ)^2*‖p.2‖^2))^4 = _
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
      simp only [one_pow,one_mul]
    simp only [inverseWeight,carrierRootMode,pow_add,h,Complex.ofReal_mul]
    rw [← mul_assoc, mul_comm (((carrierRootWeight 1 p)^d : ℝ) : ℂ), ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity),Complex.ofReal_one,one_mul]
  rw [← hId]
  exact eLpNorm_smul_le_mul_eLpNorm inverseWeight_memLp.aestronglyMeasurable
    (carrierRootMode_measurable 1 (d+4) hf).aestronglyMeasurable

/-- The even root weight is precisely the ordinary cylinder weight. -/
theorem carrierRootMode_one_even (m : ℕ) (f : PhaseFrequency → ℂ) :
    carrierRootMode 1 (2*m) f = cylinderWeightedMode m (fun l ξ => f (l,ξ)) := by
  rw [carrierRootMode_two_mul]
  funext p
  simp only [cylinderRescaledMode,cylinderWeightedMode,one_pow,one_mul]

/-- In particular an ordinary order-three price pays the first weighted
(L¹) rate, and order two pays the unweighted (L¹) time derivative. -/
theorem exists_carrierRootMode_one_le_cylinderWeighted :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (d m : ℕ) (_h : d+4 ≤ 2*m) (f : PhaseFrequency → ℂ),
      Measurable f →
      eLpNorm (carrierRootMode 1 d f) 1 phaseFrequencyMeasure ≤
        K * eLpNorm (cylinderWeightedMode m (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure := by
  obtain ⟨K,hK,h⟩ := exists_carrierRootMode_one_le_two
  refine ⟨K,hK,?_⟩
  intro d m hm f hf
  rw [← carrierRootMode_one_even]
  exact (h d f hf).trans (mul_le_mul' le_rfl (eLpNorm_carrierRootMode_mono_order 1 hm hf 2))

end QG.Scalar.Geometry.AuxiliaryPrice
