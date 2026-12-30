import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleDerivative
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedRateProduct

/-! Weighted estimates for the literal cutoff products in the
Einstein–scalar velocity and forcing rows. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRootMode_two_mul from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution

private def carrierRootNorm (d : ℕ) (f : PhaseFrequency → ℂ) : ℝ≥0∞ :=
  eLpNorm (carrierRootMode 1 d f) 2 phaseFrequencyMeasure

private theorem carrierRootNorm_congr (d : ℕ) {f g : PhaseFrequency → ℂ}
    (he : f =ᵐ[phaseFrequencyMeasure] g) : carrierRootNorm d f = carrierRootNorm d g :=
  eLpNorm_congr_ae (he.mono fun p hp => by simp only [carrierRootMode,hp])

private theorem carrierRootNorm_add_le (d : ℕ) (f g : CylinderL2) :
    carrierRootNorm d (f+g : CylinderL2) ≤ carrierRootNorm d f + carrierRootNorm d g := by
  unfold carrierRootNorm
  refine (eLpNorm_congr_ae ((Lp.coeFn_add f g).mono fun p hp => ?_)).le.trans
    (eLpNorm_add_le (by norm_num))
  simp only [carrierRootMode,hp,Pi.add_apply,mul_add]

private theorem carrierRootNorm_smul (d : ℕ) (a : ℂ) (f : CylinderL2) :
    carrierRootNorm d (a • f : CylinderL2) = ‖a‖ₑ * carrierRootNorm d f := by
  unfold carrierRootNorm
  refine (eLpNorm_congr_ae ((Lp.coeFn_smul a f).mono fun p hp => ?_)).trans
    (eLpNorm_const_smul a (carrierRootMode 1 d f) 2 phaseFrequencyMeasure)
  simp only [carrierRootMode,hp,Pi.smul_apply,smul_eq_mul]
  ring

private theorem carrierRootNorm_sum_le {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → CylinderL2) :
    carrierRootNorm d (∑ j ∈ s, f j : CylinderL2) ≤ ∑ j ∈ s, carrierRootNorm d (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,le_zero_iff]
    exact (carrierRootNorm_congr d (Lp.coeFn_zero _ _ _)).trans
      (by
        have h : carrierRootMode 1 d (0 : PhaseFrequency → ℂ) = 0 := by
          funext p
          simp only [carrierRootMode,Pi.zero_apply,mul_zero]
        simp only [carrierRootNorm,h,eLpNorm_zero])
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (carrierRootNorm_add_le d _ _).trans (add_le_add le_rfl ih)

private theorem carrierRootNorm_cut_le (d n : ℕ) (v : CylinderL2) :
    carrierRootNorm d (cylinderCut n v) ≤ carrierRootNorm d v := by
  unfold carrierRootNorm
  apply eLpNorm_mono_ae (carrierRootMode_measurable 1 d
    (Lp.stronglyMeasurable (cylinderCut n v)).measurable).aestronglyMeasurable
  filter_upwards [cylinderCut_ae n v] with p hp
  by_cases h : p ∈ cylinderCutSet n
  · simp only [carrierRootMode,hp,Set.indicator_of_mem h,le_refl]
  · simp only [carrierRootMode,hp,Set.indicator_of_notMem h,mul_zero,norm_zero]
    exact norm_nonneg _

private theorem exists_carrierRootNorm_convolution_le (d : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (a : CylinderL1) (v : CylinderL2),
      carrierRootNorm d (cylinderConvolution a v) ≤
        2 * (‖a‖ₑ * carrierRootNorm d v) +
        C * (eLpNorm v 1 phaseFrequencyMeasure * carrierRootNorm d a) := by
  obtain ⟨K,_,hK,h⟩ := exists_carrierRootMode_convolutionRaw_one_sided d
  refine ⟨K,hK,fun a v => ?_⟩
  rw [carrierRootNorm_congr d (cylinderConvolution_ae a v),Lp.enorm_def]
  exact h 1 (Lp.stronglyMeasurable a).measurable (Lp.stronglyMeasurable v).measurable

private theorem exists_carrierRootNorm_rateProduct_le (d : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (s n : ℕ) (v w : CylinderL2),
      cylinderCut n v = v → cylinderCut n w = w →
      MemLp (⇑v) 1 phaseFrequencyMeasure → MemLp (⇑w) 1 phaseFrequencyMeasure →
      let R := accelerationToCylinder s (rateProductL2 s (cylinderCutToRate s n v) (cylinderCutToRate s n w))
      carrierRootNorm d R ≤ C * (eLpNorm v 1 phaseFrequencyMeasure * carrierRootNorm d w +
        eLpNorm w 1 phaseFrequencyMeasure * carrierRootNorm d v) := by
  obtain ⟨K,_,hK,h⟩ := exists_carrierRootMode_convolutionRaw_one_sided d
  let N := (auxFourierNormalization : ℂ)
  refine ⟨‖N‖ₑ * max 2 K, ENNReal.mul_lt_top enorm_lt_top (max_lt (by norm_num) hK),?_⟩
  intro s n v w hv hw hV₁ _ R
  let V : ModeDensity := fun l k => v (l,k)
  let W : ModeDensity := fun l k => w (l,k)
  have hV (l : ℤ) : carrierCutJetDensity n v l =ᵐ[volume] V l :=
    (cylinder_ae_section (carrierCutJetDensity_ae n v) l).trans (by rw [hv])
  have hW (l : ℤ) : carrierCutJetDensity n w l =ᵐ[volume] W l :=
    (cylinder_ae_section (carrierCutJetDensity_ae n w) l).trans (by rw [hw])
  have hId : ⇑R =ᵐ[phaseFrequencyMeasure] fun p => normalizedModeProduct V W p.1 p.2 := by
    exact (accelerationToCylinder_rateProductL2_cut_ae s n v w).trans
      (EventuallyEq.of_eq (congrArg (fun f : ModeDensity => fun p : PhaseFrequency => f p.1 p.2)
        (normalizedModeProduct_congr_ae hV hW)))
  have hmV := (Lp.stronglyMeasurable v).measurable
  have hmW := (Lp.stronglyMeasurable w).measurable
  have he := cylinderConvolutionRaw_ae_modeProduct (f := V) (g := W)
    (by simpa only [V,Prod.eta] using hmV) (by simpa only [W,Prod.eta] using hmW)
    (by simpa only [V,Prod.eta] using hV₁) (by simpa only [W,Prod.eta] using Lp.memLp w)
  have hEq := hId.trans (he.mono fun p hp => by
    change N * modeProduct V W p.1 p.2 = (N • cylinderConvolutionRaw v w) p
    simp only [Pi.smul_apply,smul_eq_mul, ← hp,V,W, Prod.eta])
  rw [carrierRootNorm_congr d hEq]
  have hcomm : carrierRootMode 1 d (N • cylinderConvolutionRaw v w) =
      N • carrierRootMode 1 d (cylinderConvolutionRaw v w) := by
    funext p
    simp only [carrierRootMode,Pi.smul_apply,smul_eq_mul]
    ring
  unfold carrierRootNorm
  rw [hcomm,eLpNorm_const_smul]
  refine (mul_le_mul_right (h 1 hmV hmW) _).trans ?_
  rw [mul_assoc, mul_add (max 2 K)]
  exact mul_le_mul_right (add_le_add (mul_le_mul_left (le_max_left (2 : ℝ≥0∞) K) _)
    (mul_le_mul_left (le_max_right (2 : ℝ≥0∞) K) _)) _

end QG.Scalar.Geometry.AuxiliaryPrice
