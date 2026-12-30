import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanDuhamel
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierLongitudinalBudget

/-! Relative decay of the projected mean errors on the signed bootstrap slab. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- A finite common high ordinary Fourier bound makes the value and
spatial gradient of the sharp projection error uniformly small relative
to the square of each fixed weak scale. -/
theorem eventually_carrierMeanProjection_tail_le {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    {M : ℝ≥0∞} (hM : M < ∞) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : CylinderL2) (x : Space3),
      eLpNorm (cylinderWeightedMode 4 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ M →
      ‖carrierMeanReadout (fun l k => (cylinderCut n f - f) (l,k)) x‖ ≤ η * μ ^ 2 ∧
      ‖fderiv ℝ (carrierMeanReadout (fun l k => (cylinderCut n f - f) (l,k))) x‖ ≤ η * μ ^ 2 := by
  obtain ⟨K₀, hK₀, hVal⟩ := exists_carrierMeanReadout_cut_tail_bound
  obtain ⟨K₁, hK₁, hDer⟩ := exists_enorm_fderiv_carrierMeanReadout_cut_tail_bound
  let δ := ENNReal.ofReal (η * μ ^ 2)
  have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℝ)^2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hTail (h : ℕ) (hh : h ≠ 0) :
      Tendsto (fun n : ℕ => ENNReal.ofReal (((1 + (n : ℝ)^2)^h)⁻¹)) atTop (𝓝 0) := by
    have hInv := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hh).comp hbase)
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hInv
  have hLim (K : ℝ≥0∞) (hK : K < ∞) (h : ℕ) (hh : h ≠ 0) :
      Tendsto (fun n : ℕ => K * ENNReal.ofReal (((1 + (n : ℝ)^2)^h)⁻¹) * M) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul (hTail h hh) (Or.inr hK.ne)) (Or.inr hM.ne)
  filter_upwards [(hLim K₀ hK₀ 2 two_ne_zero).eventually_lt_const hδ,
    (hLim K₁ hK₁ 1 one_ne_zero).eventually_lt_const hδ] with n hn₀ hn₁
  intro f x hf
  have hV := (hVal n 2 f x).trans (mul_le_mul_right hf _)
  have hD := (hDer n 1 f x (hf.trans_lt hM)).trans (mul_le_mul_right hf _)
  constructor
  · simpa only [δ, toReal_enorm, ENNReal.toReal_ofReal (by positivity : 0 ≤ η * μ ^ 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hV.trans hn₀.le)
  · simpa only [δ, toReal_enorm, ENNReal.toReal_ofReal (by positivity : 0 ≤ η * μ ^ 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hD.trans hn₁.le)

/-- A relative forcing discrepancy contributes only to the quadratic
entrance constant in the signed mean-rate inequality. -/
theorem carrierMeanBudget_absorb_relative_defect {μ T C C₀ η t : ℝ}
    (hT : |t| ≤ T) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (B W E : ℝ → ℝ) (hW : ContinuousOn W (uIcc 0 t)) (hE : ContinuousOn E (uIcc 0 t))
    (hErr : ∀ s ∈ uIcc 0 t, E s ≤ η * μ ^ 2)
    (hB : B t ≤ C₀ * μ ^ 2 + (1 + T) *
      ∫ s in Ι 0 t, (C * (μ ^ 2 + μ * W s) + E s)) :
    B t ≤ (C₀ + (1 + T) * (C + η) * T) * μ ^ 2 +
      ((1 + T) * C) * μ * ∫ s in Ι 0 t, W s := by
  have hT₀ : 0 ≤ T := (abs_nonneg t).trans hT
  have hM : ContinuousOn (fun s => C * (μ ^ 2 + μ * W s)) (uIcc 0 t) :=
    (continuousOn_const.add (hW.const_mul μ)).const_mul C
  have hJ : ContinuousOn (fun s => (C + η) * μ ^ 2 + C * μ * W s) (uIcc 0 t) :=
    continuousOn_const.add (hW.const_mul _)
  have hpt (s : ℝ) (hs : s ∈ Ι 0 t) :
      C * (μ ^ 2 + μ * W s) + E s ≤ (C + η) * μ ^ 2 + C * μ * W s := by
    have he := hErr s (uIoc_subset_uIcc hs)
    linarith only [he]
  have hI := integral_mono_ae (intervalIntegrable_iff.mp ((hM.add hE).intervalIntegrable (μ := volume)))
    (intervalIntegrable_iff.mp (hJ.intervalIntegrable (μ := volume)))
    ((ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall hpt))
  have hW' := intervalIntegrable_iff.mp (hW.intervalIntegrable (μ := volume))
  have hiC : IntegrableOn (fun _ : ℝ => (C+η) * μ ^ 2) (Ι 0 t) :=
    intervalIntegrable_iff.mp (intervalIntegrable_const (μ := volume))
  have hInt : (∫ s in Ι 0 t, (C * (μ ^ 2 + μ * W s) + E s)) ≤
      |t| * ((C + η) * μ ^ 2) + C * μ * ∫ s in Ι 0 t, W s := by
    refine hI.trans_eq ?_
    rw [integral_add hiC (hW'.const_mul _), integral_const_mul (C * μ), setIntegral_const,
      measureReal_def, Real.volume_uIoc, sub_zero, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  have hmC : 0 ≤ (C + η) * μ ^ 2 := by positivity
  have hFac : 0 ≤ 1 + T := by positivity
  calc
    _ ≤ C₀ * μ ^ 2 + (1 + T) *
        (|t| * ((C + η) * μ ^ 2) + C * μ * ∫ s in Ι 0 t, W s) :=
      hB.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hInt hFac))
    _ ≤ C₀ * μ ^ 2 + (1 + T) *
        (T * ((C + η) * μ ^ 2) + C * μ * ∫ s in Ι 0 t, W s) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hT hmC) le_rfl) hFac)
    _ = _ := by ring

end QG.Scalar.Geometry.AuxiliaryPrice
