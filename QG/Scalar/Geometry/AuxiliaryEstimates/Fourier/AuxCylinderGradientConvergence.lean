import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderUncutDerivative

/-! The shifted gradient preserves the weighted convergence needed for Fourier readout. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private weightedCylinder_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWeightedConvergence
open private norm_auxModeMultiplier_le_cylinderWeight cylinderCutDerivative_fixed_ae from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderUncutDerivative

local notation "W[" s "]" => fun v : CylinderL2 => cylinderWeightedMode s (fun l k => v (l,k))

private theorem eLpNorm_weightedCylinder_mono (m n : ℕ) (hmn : m ≤ n) (w : CylinderL2) :
    eLpNorm (W[m] w) 2 phaseFrequencyMeasure ≤ eLpNorm (W[n] w) 2 phaseFrequencyMeasure := by
  apply eLpNorm_mono (weightedCylinder_measurable m w).aestronglyMeasurable
  intro p
  have hw : (1 : ℝ) ≤ 1 + (p.1 : ℝ)^2 + ‖p.2‖^2 := by
    nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg ‖p.2‖]
  simp only [cylinderWeightedMode, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hw) _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw hmn) (norm_nonneg _)

/-- An actual shifted derivative costs at most one ordinary cylinder weight
exponent. The bound applies to every representative with the same density. -/
theorem eLpNorm_cylinderWeightedDerivative_le (Q : ℝ) (i : Axis) (m : ℕ) {w d : CylinderL2}
    (hd : ⇑d =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (⇑w)) :
    eLpNorm (W[m] d) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (1 + |Q|) * eLpNorm (W[m+1] w) 2 phaseFrequencyMeasure := by
  rw [show ENNReal.ofReal (1 + |Q|) = ‖(1 + |Q| : ℝ)‖ₑ by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)], ← eLpNorm_const_smul]
  apply eLpNorm_mono_ae (weightedCylinder_measurable m d).aestronglyMeasurable
  filter_upwards [hd] with p hp
  let B : ℝ := 1 + (p.1 : ℝ)^2 + ‖p.2‖^2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  change ‖((B^m : ℝ) : ℂ) * d p‖ ≤ ‖(1 + |Q| : ℝ) • (((B^(m+1) : ℝ) : ℂ) * w p)‖
  rw [hp]
  simp only [cylinderDerivativeDensity, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 + |Q|), Real.norm_of_nonneg (pow_nonneg hB _)]
  calc
    _ ≤ B^m * (((1+|Q|)*B) * ‖w p‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (norm_auxModeMultiplier_le_cylinderWeight Q i p) (norm_nonneg _)) (pow_nonneg hB _)
    _ = _ := by rw [pow_succ]; ring

/-- Exponent five on the state gives exponent two on its exact uncut gradient. -/
theorem eLpNorm_cylinderUncutDerivative_weightTwo_le (Q : ℝ) (i : Axis) (w : CylinderL2)
    (hw : MemLp (W[1] w) 2 phaseFrequencyMeasure) :
    eLpNorm (W[2] (cylinderUncutDerivative Q i w hw)) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (1 + |Q|) * eLpNorm (W[5] w) 2 phaseFrequencyMeasure :=
  (eLpNorm_cylinderWeightedDerivative_le Q i 2 (cylinderUncutDerivative_ae Q i w hw)).trans
    (mul_le_mul' le_rfl (eLpNorm_weightedCylinder_mono 3 5 (by decide) w))

/-- The actual cutoff and limiting shifted gradients are uniformly bounded
at exponent two and converge in that same weighted norm on the given dates. -/
theorem exists_cylinderUncutGradient_weightTwo_of_uniform {T : Set ℝ}
    {u : ℕ → ℝ → CylinderL2} {U : ℝ → CylinderL2} (Q : ℝ) (i : Axis)
    (hu : TendstoUniformlyOn u U atTop T) {A : ℝ≥0∞} (hA : A < ∞)
    (hHigh : ∀ᶠ n in atTop, ∀ t ∈ T, eLpNorm (W[5] (u n t)) 2 phaseFrequencyMeasure ≤ A)
    (hCut : ∀ᶠ n in atTop, ∀ t ∈ T, cylinderCut n (u n t) = u n t) :
    ∃ d : ℝ → CylinderL2,
      (∀ t ∈ T, ⇑(d t) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (⇑(U t))) ∧
      TendstoUniformlyOn (fun n t => cylinderCutDerivative Q n i (u n t)) d atTop T ∧
      (∀ᶠ n in atTop, ∀ t ∈ T, eLpNorm (W[2] (cylinderCutDerivative Q n i (u n t)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (1 + |Q|) * A) ∧
      (∀ t ∈ T, eLpNorm (W[2] (d t)) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal (1 + |Q|) * A) ∧
      (∀ ε > (0 : ℝ≥0∞), ∀ᶠ n in atTop, ∀ t ∈ T,
        eLpNorm (W[2] (cylinderCutDerivative Q n i (u n t) - d t)) 2 phaseFrequencyMeasure < ε) := by
  obtain ⟨d,hd,hdLim⟩ := exists_cylinderUncutDerivative_of_uniform Q i hu 4 (by decide) hA hHigh hCut
  refine ⟨d,hd,hdLim,?_,?_,?_⟩
  · filter_upwards [hHigh,hCut] with n hH hC t ht
    exact (eLpNorm_cylinderWeightedDerivative_le Q i 2 (cylinderCutDerivative_fixed_ae Q n i _ (hC t ht))).trans
      (mul_le_mul' le_rfl ((eLpNorm_weightedCylinder_mono 3 5 (by decide) _).trans (hH t ht)))
  · intro t ht
    have hU := cylinderWeightedNorm_le_of_tendsto 5 (hu.tendsto_at ht) (hHigh.mono fun _ hn => hn t ht)
    exact (eLpNorm_cylinderWeightedDerivative_le Q i 2 (hd t ht)).trans
      (mul_le_mul' le_rfl ((eLpNorm_weightedCylinder_mono 3 5 (by decide) _).trans hU))
  · intro ε hε
    let C := ENNReal.ofReal (1 + |Q|)
    have hC : C ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hCt : C ≠ ∞ := ENNReal.ofReal_ne_top
    have hδ : 0 < ε / C := ENNReal.div_pos hε.ne' hCt
    filter_upwards [hCut, eventually_cylinderWeightedNorm_sub_lt_of_uniform hu 3 2
      (by decide) hA hHigh _ hδ] with n hCut hClose t ht
    have he : ⇑(cylinderCutDerivative Q n i (u n t) - d t) =ᵐ[phaseFrequencyMeasure]
        cylinderDerivativeDensity Q i (⇑(u n t-U t)) := by
      filter_upwards [Lp.coeFn_sub (cylinderCutDerivative Q n i (u n t)) (d t), Lp.coeFn_sub (u n t) (U t),
        cylinderCutDerivative_fixed_ae Q n i _ (hCut t ht), hd t ht] with p h₁ h₂ h₃ h₄
      simp only [h₁, h₂, h₃, h₄, Pi.sub_apply, cylinderDerivativeDensity, mul_sub]
    refine (eLpNorm_cylinderWeightedDerivative_le Q i 2 he).trans_lt ?_
    rw [show ε = C * (ε / C) by rw [mul_comm, ENNReal.div_mul_cancel hC hCt]]
    exact ENNReal.mul_lt_mul_right hC hCt (hClose t ht)

end QG.Scalar.Geometry.AuxiliaryPrice
