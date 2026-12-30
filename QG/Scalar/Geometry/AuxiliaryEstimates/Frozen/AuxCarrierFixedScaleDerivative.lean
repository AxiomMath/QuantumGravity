import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedTaylor
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledCutJet

/-! The physical derivative in the projected equations costs one
ordinary cylindrical Fourier derivative at the chosen frequency. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRootWeight_nonneg carrierRootMode_two_mul from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution

theorem carrierRootWeight_one_le (ε : ℝ) (p : PhaseFrequency) :
    1 ≤ carrierRootWeight ε p := by
  nth_rw 1 [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  have hh : 0 ≤ (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2 := by positivity
  linarith

theorem eLpNorm_carrierRootMode_mono_order (ε : ℝ) {d m : ℕ} (h : d ≤ m)
    {f : PhaseFrequency → ℂ} (hf : Measurable f) (q : ℝ≥0∞) :
    eLpNorm (carrierRootMode ε d f) q phaseFrequencyMeasure ≤
      eLpNorm (carrierRootMode ε m f) q phaseFrequencyMeasure := by
  apply eLpNorm_mono (carrierRootMode_measurable ε d hf).aestronglyMeasurable
  intro p
  simp only [norm_carrierRootMode]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (carrierRootWeight_one_le ε p) h) (norm_nonneg _)

private theorem norm_auxModeMultiplier_le_cylinderSqrt (Q : ℝ) (i : Axis) (p : PhaseFrequency) :
    ‖auxModeMultiplier Q i p.1 p.2‖ ≤ (1 + |Q|) * Real.sqrt (1 + (p.1 : ℝ)^2 + ‖p.2‖^2) := by
  let W := 1 + (p.1 : ℝ)^2 + ‖p.2‖^2
  have hShift := norm_add_le p.2 ((Q * (p.1 : ℝ)) • axis 2)
  have hAxis : ‖axis (2 : Axis)‖ = 1 := by simp [axis]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, hAxis, mul_one] at hShift
  have hFreq : ‖p.2‖ ≤ Real.sqrt W := (Real.le_sqrt (norm_nonneg _) (by dsimp [W]; positivity)).mpr
    (by dsimp [W]; nlinarith [sq_nonneg (p.1 : ℝ)])
  have hMode : |(p.1 : ℝ)| ≤ Real.sqrt W := (Real.le_sqrt (abs_nonneg _) (by dsimp [W]; positivity)).mpr
    (by dsimp [W]; nlinarith [sq_abs (p.1 : ℝ),sq_nonneg ‖p.2‖])
  exact (norm_auxModeMultiplier_le Q i p.1 p.2).trans
    (hShift.trans ((add_le_add hFreq (mul_le_mul_of_nonneg_left hMode (abs_nonneg Q))).trans_eq (by ring)))

private theorem norm_auxModeMultiplier_le_ordinary_root (Q : ℝ) (i : Axis) (p : PhaseFrequency) :
    ‖auxModeMultiplier Q i p.1 p.2‖ ≤ (1 + |Q|) * carrierRootWeight 1 p := by
  simpa only [carrierRootWeight,one_pow,one_mul] using norm_auxModeMultiplier_le_cylinderSqrt Q i p

theorem eLpNorm_carrierRootMode_cutDerivative_le (Q : ℝ) (n d : ℕ) (i : Axis)
    (v : CylinderL2) (q : ℝ≥0∞) :
    eLpNorm (carrierRootMode 1 d (cylinderCutDerivative Q n i v)) q phaseFrequencyMeasure ≤
      ENNReal.ofReal (1 + |Q|) * eLpNorm (carrierRootMode 1 (d+1) v) q phaseFrequencyMeasure := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q
    (carrierRootMode_measurable 1 d
      (Lp.stronglyMeasurable (cylinderCutDerivative Q n i v)).measurable).aestronglyMeasurable
  filter_upwards [cylinderCutDerivative_ae Q n i v] with p hp
  by_cases h : p ∈ cylinderCutSet n
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_carrierRootMode,norm_carrierRootMode,hp,Set.indicator_of_mem h,norm_mul,pow_succ]
    calc
      _ ≤ carrierRootWeight 1 p ^ d * (((1 + |Q|) * carrierRootWeight 1 p) * ‖v p‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_auxModeMultiplier_le_ordinary_root Q i p) (norm_nonneg _))
          (pow_nonneg (carrierRootWeight_nonneg 1 p) _)
      _ = _ := by ring
  · simp only [carrierRootMode,hp,Set.indicator_of_notMem h,mul_zero,enorm_zero,zero_le]

/-- A projected envelope word is bounded by the radial multiplier of
the same total order, with identity slots retained. -/
theorem enorm_cylinderRescaledCutJet_le_rootMode (ε : ℝ) {d : ℕ}
    (I : Fin d → Option Index) (n : ℕ) (v : CylinderL2) :
    ‖cylinderRescaledCutJet ε I n v‖ₑ ≤ eLpNorm (carrierRootMode ε d v) 2 phaseFrequencyMeasure := by
  rw [Lp.enorm_def]
  apply eLpNorm_mono_ae (Lp.stronglyMeasurable (cylinderRescaledCutJet ε I n v)).aestronglyMeasurable
  filter_upwards [cylinderRescaledCutJet_ae ε I n v] with p hp
  by_cases h : p ∈ cylinderCutSet n
  · rw [hp, Set.indicator_of_mem h,norm_carrierRootMode]
    simp only [cylinderEnvelopeDifferentiated,norm_mul,norm_prod]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have he : (∏ _j : Fin d, carrierRootWeight ε p) = carrierRootWeight ε p ^ d := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [← he]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
      (sq_le_sq₀ (norm_nonneg _) (carrierRootWeight_nonneg ε p)).mp (by
        rw [carrierRootWeight,Real.sq_sqrt (by positivity),← sum_norm_sq_cylinderEnvelopeEnergySymbol]
        exact Finset.single_le_sum (f := fun j : Option Index => ‖cylinderEnvelopeEnergySymbol ε j p‖^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (I j))))
  · rw [hp,Set.indicator_of_notMem h,norm_zero]
    exact norm_nonneg _

end QG.Scalar.Geometry.AuxiliaryPrice
