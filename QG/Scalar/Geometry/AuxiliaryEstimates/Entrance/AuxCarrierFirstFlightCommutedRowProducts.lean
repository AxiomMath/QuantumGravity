import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedMeanRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedRateProduct
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedQuadratic

/-! Weighted Fourier L¹ prices for the actual mean forcing products. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private density density_measurable meanPrice meanPrice_add_le from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedMeanRows

private abbrev coeffDensity (a : CylinderL1) : ModeDensity := fun l k => a (l,k)

private theorem coeffDensity_measurable (a : CylinderL1) (l : ℤ) :
    Measurable (coeffDensity a l) :=
  (Lp.stronglyMeasurable a).measurable.comp (measurable_const.prodMk measurable_id)

private theorem modeNorm_cylinderConvolution_le (m : ℕ) (a : CylinderL1) (v : CylinderL2) :
    modeSourceNorm m 1 (density (cylinderConvolution a v)) ≤
      ENNReal.ofReal ((2 : ℝ)^m) * (modeSourceNorm m 1 (coeffDensity a) * modeSourceNorm m 1 (density v)) := by
  have h := (cylinderConvolution_ae a v).trans (cylinderConvolutionRaw_ae_modeProduct
    (f := coeffDensity a) (g := density v) (Lp.stronglyMeasurable a).measurable
    (Lp.stronglyMeasurable v).measurable (Lp.memLp a) (Lp.memLp v))
  rw [modeSourceNorm_congr_ae (cylinder_ae_section h)]
  exact modeProduct_L1 (coeffDensity_measurable a) (density_measurable v)

private theorem meanPrice_le_full (m : ℕ) (v : CylinderL2) :
    meanPrice m v ≤ modeSourceNorm m 1 (density v) :=
  modeSourceNorm_mean_le m 1 (density_measurable v)

theorem meanPrice_convolution_le (m : ℕ) (a : CylinderL1) (v : CylinderL2)
    {C V : ℝ≥0∞} (ha : modeSourceNorm m 1 (coeffDensity a) ≤ C)
    (hv : modeSourceNorm m 1 (density v) ≤ V) :
    meanPrice m (cylinderConvolution a v) ≤ ENNReal.ofReal ((2 : ℝ)^m) * (C*V) :=
  (meanPrice_le_full m _).trans ((modeNorm_cylinderConvolution_le m a v).trans
    (mul_le_mul_right (mul_le_mul' ha hv) _))

private theorem meanPrice_smul_le (m : ℕ) (z : ℂ) (v : CylinderL2) :
    meanPrice m (z • v) ≤ ‖z‖ₑ * modeSourceNorm m 1 (density v) := by
  refine (meanPrice_le_full m _).trans ?_
  have h : ∀ l, density (z • v) l =ᵐ[volume] fun k => z * density v l k :=
    cylinder_ae_section (Lp.coeFn_smul z v)
  rw [modeSourceNorm_congr_ae h, modeSourceNorm_const_mul]

theorem modeNorm_reachedRateProduct_le (m s n : ℕ) (v w : CylinderL2) {V W : ℝ≥0∞}
    (hv : modeSourceNorm m 1 (density v) ≤ V) (hw : modeSourceNorm m 1 (density w) ≤ W) :
    modeSourceNorm m 1 (density (accelerationToCylinder s
      (rateProductL2 s (cylinderCutToRate s n v) (cylinderCutToRate s n w)))) ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ)^m)) * (V*W) := by
  rw [modeSourceNorm_congr_ae (cylinder_ae_section (accelerationToCylinder_rateProductL2_cut_ae s n v w))]
  have hCut (u : CylinderL2) : modeSourceNorm m 1 (carrierCutJetDensity n u) ≤
      modeSourceNorm m 1 (density u) := by
    rw [modeSourceNorm_congr_ae (cylinder_ae_section (carrierCutJetDensity_ae n u))]
    exact modeSourceNorm_cylinderCut_le_of_ae m n u _ EventuallyEq.rfl
  exact (normalizedModeProduct_L1 (carrierCutJetDensity_measurable n v)
    (carrierCutJetDensity_measurable n w)).trans
    (mul_le_mul_right (mul_le_mul' ((hCut v).trans hv) ((hCut w).trans hw)) _)

theorem meanPrice_quadratic_le {c : Constants} (P : ReducedTaylorData c) (m s n : ℕ)
    (Z : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (j : ReducedComponent) (k l : ReducedRate) {C V : ℝ≥0∞}
    (hC : modeSourceNorm m 1 (coeffDensity
      (normalizedCylinderCoefficient s (coefficientTail P s Z (.inr (j,k,l))))) ≤ C)
    (hV : ∀ k, modeSourceNorm m 1 (density (u (.inr k))) ≤ V) :
    let B := ENNReal.ofReal ((2 : ℝ)^m)
    let N := ‖(auxFourierNormalization : ℂ)‖ₑ
    let G := ‖(reducedCoefficient c (.inr (j,k,l)) 0 : ℂ)‖ₑ
    meanPrice m (accelerationToCylinder s (applyCoefficient P s Z (.inr (j,k,l))
      (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))) ≤
      (G+B*C) * (N*B*(V*V)) := by
  intro B N G
  rw [accelerationToCylinder_applyCoefficient_eq]
  have hV' := modeNorm_reachedRateProduct_le m s n (u (.inr k)) (u (.inr l)) (hV k) (hV l)
  let T := accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
  let a := normalizedCylinderCoefficient s (coefficientTail P s Z (.inr (j,k,l)))
  let z : ℂ := reducedCoefficient c (.inr (j,k,l)) 0
  have h₁ : meanPrice m (z • T) ≤ G*(N*B*(V*V)) :=
    (meanPrice_smul_le m z T).trans (mul_le_mul_right hV' G)
  have h₂ : meanPrice m (cylinderConvolution a T) ≤ B*(C*(N*B*(V*V))) :=
    meanPrice_convolution_le m a T hC hV'
  exact (meanPrice_add_le m _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end QG.Scalar.Geometry.AuxiliaryPrice
