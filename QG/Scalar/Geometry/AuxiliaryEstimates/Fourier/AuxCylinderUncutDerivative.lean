import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWeightedConvergence
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutComparison

/-! The uncut derivative is the same shifted Fourier multiplier as at finite cutoff. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private weightedCylinder_measurable weightedCylinder_sub from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWeightedConvergence

local notation "W[" s "]" => fun v : CylinderL2 =>
  cylinderWeightedMode s (fun l k => v (l,k))

private theorem norm_auxModeMultiplier_le_cylinderWeight (Q : ℝ) (i : Axis) (p : PhaseFrequency) :
    ‖auxModeMultiplier Q i p.1 p.2‖ ≤
      (1 + |Q|) * (1 + (p.1 : ℝ)^2 + ‖p.2‖^2) := by
  have hf := norm_add_le p.2 ((Q * (p.1 : ℝ)) • axis 2)
  have haxis : ‖axis (2 : Axis)‖ = 1 := by simp [axis]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, haxis, mul_one] at hf
  have hk : ‖p.2‖ ≤ 1 + (p.1 : ℝ)^2 + ‖p.2‖^2 := by
    nlinarith [sq_nonneg (‖p.2‖ - 1), sq_nonneg (p.1 : ℝ)]
  have hl : |(p.1 : ℝ)| ≤ 1 + (p.1 : ℝ)^2 + ‖p.2‖^2 := by
    have h := sq_nonneg (|(p.1 : ℝ)| - 1)
    nlinarith [h, sq_abs (p.1 : ℝ), sq_nonneg ‖p.2‖]
  exact (norm_auxModeMultiplier_le Q i p.1 p.2).trans (hf.trans
    ((add_le_add hk (mul_le_mul_of_nonneg_left hl (abs_nonneg Q))).trans_eq (by ring)))

private theorem cylinderDerivativeDensity_pointwise_bound (Q : ℝ) (i : Axis) (w : CylinderL2)
    (p : PhaseFrequency) :
    ‖cylinderDerivativeDensity Q i (⇑w) p‖ ≤ ‖((1+|Q| : ℝ) • W[1] w) p‖ := by
  have hQ : 0 ≤ 1 + |Q| := by positivity
  have hW : (0 : ℝ) ≤ 1 + (p.1 : ℝ)^2 + ‖p.2‖^2 := by positivity
  simp only [cylinderDerivativeDensity, cylinderWeightedMode, Pi.smul_apply, pow_one,
    norm_smul, Real.norm_of_nonneg hQ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hW,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_auxModeMultiplier_le_cylinderWeight Q i p) (norm_nonneg _)

/-- Multiplication by the actual shifted derivative symbol is defined
in cylindrical L² on the ordinary order-two Fourier domain. -/
theorem memLp_cylinderDerivativeDensity (Q : ℝ) (i : Axis) (w : CylinderL2)
    (hw : MemLp (W[1] w) 2 phaseFrequencyMeasure) :
    MemLp (cylinderDerivativeDensity Q i (⇑w)) 2 phaseFrequencyMeasure :=
  (hw.const_smul (1 + |Q| : ℝ)).mono
    (cylinderDerivativeDensity_measurable Q i (Lp.stronglyMeasurable w).measurable).aestronglyMeasurable
    (Eventually.of_forall (cylinderDerivativeDensity_pointwise_bound Q i w))

/-- The uncut derivative as a cylindrical L² value. -/
def cylinderUncutDerivative (Q : ℝ) (i : Axis) (w : CylinderL2)
    (hw : MemLp (W[1] w) 2 phaseFrequencyMeasure) : CylinderL2 :=
  (memLp_cylinderDerivativeDensity Q i w hw).toLp _

theorem cylinderUncutDerivative_ae (Q : ℝ) (i : Axis) (w : CylinderL2)
    (hw : MemLp (W[1] w) 2 phaseFrequencyMeasure) :
    ⇑(cylinderUncutDerivative Q i w hw) =ᵐ[phaseFrequencyMeasure]
      cylinderDerivativeDensity Q i (⇑w) :=
  (memLp_cylinderDerivativeDensity Q i w hw).coeFn_toLp

private theorem eLpNorm_cylinderDerivativeDensity_le (Q : ℝ) (i : Axis) (w : CylinderL2) :
    eLpNorm (cylinderDerivativeDensity Q i (⇑w)) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (1 + |Q|) * eLpNorm (W[1] w) 2 phaseFrequencyMeasure := by
  have h := eLpNorm_mono (p := 2) (μ := phaseFrequencyMeasure)
    (cylinderDerivativeDensity_measurable Q i (Lp.stronglyMeasurable w).measurable).aestronglyMeasurable
    (cylinderDerivativeDensity_pointwise_bound Q i w)
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity : 0 ≤ 1+|Q|)] at h

private theorem cylinderCutDerivative_fixed_ae (Q : ℝ) (n : ℕ) (i : Axis) (u : CylinderL2)
    (hu : cylinderCut n u = u) : ⇑(cylinderCutDerivative Q n i u) =ᵐ[phaseFrequencyMeasure]
      cylinderDerivativeDensity Q i (⇑u) := by
  have hp := cylinderCut_ae n u
  rw [hu] at hp
  filter_upwards [hp, cylinderCutDerivative_ae Q n i u] with p hp hd
  by_cases hp' : p ∈ cylinderCutSet n
  · simp [hd, hp', cylinderDerivativeDensity]
  · have hz : u p = 0 := hp.trans (indicator_of_notMem hp' _)
    simp [hd, hp', cylinderDerivativeDensity, hz]

private theorem enorm_cylinderCutDerivative_sub_le (Q : ℝ) (n : ℕ) (i : Axis)
    (u v d : CylinderL2) (hu : cylinderCut n u = u)
    (hd : ⇑d =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (⇑v)) :
    ‖cylinderCutDerivative Q n i u - d‖ₑ ≤ ENNReal.ofReal (1 + |Q|) *
      eLpNorm (W[1] (u-v)) 2 phaseFrequencyMeasure := by
  rw [Lp.enorm_def]
  have he : ⇑(cylinderCutDerivative Q n i u - d) =ᵐ[phaseFrequencyMeasure]
      cylinderDerivativeDensity Q i (⇑(u-v)) := by
    filter_upwards [Lp.coeFn_sub (cylinderCutDerivative Q n i u) d, Lp.coeFn_sub u v,
      cylinderCutDerivative_fixed_ae Q n i u hu, hd] with p h₁ h₂ h₃ h₄
    simp only [h₁, h₃, h₄, Pi.sub_apply, cylinderDerivativeDensity, h₂, mul_sub]
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_cylinderDerivativeDensity_le Q i (u-v)

private theorem weightedCylinder_one_le (m : ℕ) (hm : 1 ≤ m) (w : CylinderL2) :
    eLpNorm (W[1] w) 2 phaseFrequencyMeasure ≤ eLpNorm (W[m] w) 2 phaseFrequencyMeasure := by
  apply eLpNorm_mono (weightedCylinder_measurable 1 w).aestronglyMeasurable
  intro p
  have hw : (1 : ℝ) ≤ 1 + (p.1 : ℝ)^2 + ‖p.2‖^2 := by
    nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg ‖p.2‖]
  simp only [cylinderWeightedMode, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hw) _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw hm) (norm_nonneg _)

/-- The same attained cutoff states converge in their actual shifted
spatial derivatives. The derivative limit is taken on the original
counting-times-Lebesgue product measure and on the same time set. -/
theorem exists_cylinderUncutDerivative_of_uniform {T : Set ℝ}
    {u : ℕ → ℝ → CylinderL2} {v : ℝ → CylinderL2}
    (Q : ℝ) (i : Axis) (hu : TendstoUniformlyOn u v atTop T) (h : ℕ) (hh : h ≠ 0)
    {A : ℝ≥0∞} (hA : A < ∞)
    (hHigh : ∀ᶠ n in atTop, ∀ t ∈ T, eLpNorm (W[1+h] (u n t)) 2 phaseFrequencyMeasure ≤ A)
    (hCut : ∀ᶠ n in atTop, ∀ t ∈ T, cylinderCut n (u n t) = u n t) :
    ∃ d : ℝ → CylinderL2,
      (∀ t ∈ T, ⇑(d t) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (⇑(v t))) ∧
      TendstoUniformlyOn (fun n t => cylinderCutDerivative Q n i (u n t)) d atTop T := by
  classical
  have hD (t : ℝ) (ht : t ∈ T) : MemLp (W[1] (v t)) 2 phaseFrequencyMeasure :=
    ((weightedCylinder_one_le (1+h) (by omega) (v t)).trans
      (cylinderWeightedNorm_le_of_tendsto (1+h) (hu.tendsto_at ht)
        (hHigh.mono fun _ hn => hn t ht))).trans_lt hA
  let d (t : ℝ) := if ht : t ∈ T then cylinderUncutDerivative Q i (v t) (hD t ht) else 0
  have hd (t : ℝ) (ht : t ∈ T) : ⇑(d t) =ᵐ[phaseFrequencyMeasure]
      cylinderDerivativeDensity Q i (⇑(v t)) := by
    simpa only [d, dite_eq_left ht] using cylinderUncutDerivative_ae Q i (v t) (hD t ht)
  refine ⟨d,hd,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  let C := ENNReal.ofReal (1 + |Q|)
  have hC₀ : C ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hCtop : C ≠ ∞ := ENNReal.ofReal_ne_top
  let δ : ℝ≥0∞ := ENNReal.ofReal ε / C
  have hδ : 0 < δ := ENNReal.div_pos (ENNReal.ofReal_pos.mpr hε).ne' hCtop
  have hEq : C * δ = ENNReal.ofReal ε := by
    rw [mul_comm]
    exact ENNReal.div_mul_cancel hC₀ hCtop
  filter_upwards [hCut, eventually_cylinderWeightedNorm_sub_lt_of_uniform hu 1 h hh hA hHigh δ hδ]
    with n hn hClose t ht
  have he := (enorm_cylinderCutDerivative_sub_le Q n i (u n t) (v t) (d t) (hn t ht) (hd t ht)).trans_lt
    (ENNReal.mul_lt_mul_right hC₀ hCtop (hClose t ht))
  rw [hEq, ← ofReal_norm] at he
  rw [dist_comm, dist_eq_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp he

end QG.Scalar.Geometry.AuxiliaryPrice
