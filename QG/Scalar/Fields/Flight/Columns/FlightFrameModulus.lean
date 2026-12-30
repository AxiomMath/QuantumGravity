import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Uniform bounds on the angular inverse from its weighted first moment. -/

noncomputable section

open MeasureTheory
open scoped FourierTransform InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem angularInverse_integral (d : Space3 → ℂ) (x : Space3) :
    radialAngularInverse d x = (radialAngularFactor : ℂ) *
      ∫ k, cis ⟪k,x⟫_ℝ * d k := by
  have h : 0 < 2 * Real.pi := by positivity
  rw [radialAngularInverse, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun k => ?_)
  change Complex.exp (↑(2 * Real.pi * ⟪k, (2 * Real.pi)⁻¹ • x⟫_ℝ) * Complex.I) • d k =
    cis ⟪k,x⟫_ℝ * d k
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  simp [cis, smul_eq_mul, mul_comm Complex.I]

private theorem phase_norm (a : ℝ) : ‖cis a‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal a

private theorem phase_sub_le (a c : ℝ) : ‖cis a - cis c‖ ≤ |a - c| := by
  have h : cis a - cis c = (cis (a - c) - 1) * cis c := by
    rw [sub_mul, one_mul, cis, cis, cis, ← Complex.exp_add, ← mul_add,
      ← Complex.ofReal_add, sub_add_cancel]
  rw [h, norm_mul, phase_norm, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem flight_frame_modulus {b D : ℝ} (hb : 0 < b) (hD : 0 ≤ D) :
    ∃ K ≥ (1:ℝ), ∀ {d : Space3 → ℂ}, Integrable d →
    let f := fun k : Space3 => (1+b*‖k‖)^1 * ‖d k‖
    Integrable f → lpNorm f 1 volume ≤ D →
    ∀ x y : Space3, ‖radialAngularInverse d x‖ ≤ K ∧
      ‖radialAngularInverse d x - radialAngularInverse d y‖ ≤ K * min 1 ‖x-y‖ := by
  let C : ℝ := max 2 b⁻¹
  let K : ℝ := max 1 (‖radialAngularFactor‖ * (C * D))
  have hC : (2 : ℝ) ≤ C := le_max_left _ _
  have hK : ‖radialAngularFactor‖ * (C * D) ≤ K := le_max_right _ _
  refine ⟨K, le_max_left _ _, ?_⟩
  intro d hd f hf hLp x y
  have hWeight (k : Space3) : ‖d k‖ ≤ f k := by
    change ‖d k‖ ≤ (1 + b * ‖k‖) ^ 1 * ‖d k‖
    rw [pow_one]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (mul_nonneg hb.le (norm_nonneg _)))
  have hMoment (k : Space3) : ‖k‖ * ‖d k‖ ≤ C * f k := by
    calc
      ‖k‖ * ‖d k‖ = b⁻¹ * ((b * ‖k‖) * ‖d k‖) := by
        rw [← mul_assoc b⁻¹, ← mul_assoc b⁻¹, inv_mul_cancel₀ hb.ne', one_mul]
      _ ≤ b⁻¹ * f k := by
        change b⁻¹ * ((b * ‖k‖) * ‖d k‖) ≤ b⁻¹ * ((1 + b * ‖k‖) ^ 1 * ‖d k‖)
        rw [pow_one]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
          (inv_nonneg.mpr hb.le)
      _ ≤ C * f k := mul_le_mul_of_nonneg_right (le_max_right _ _)
        ((norm_nonneg _).trans (hWeight k))
  have hfNorm (k : Space3) : ‖f k‖ = f k :=
    Real.norm_of_nonneg ((norm_nonneg _).trans (hWeight k))
  have hInt : (∫ k, f k) ≤ D := by
    rw [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable] at hLp
    simpa only [hfNorm] using hLp
  let g (z k : Space3) : ℂ := cis ⟪k,z⟫_ℝ * d k
  have hgNorm (z k : Space3) : ‖g z k‖ = ‖d k‖ := by
    simp only [g, norm_mul, phase_norm, one_mul]
  have hg (z : Space3) : Integrable (g z) := by
    have hPhase : Continuous (fun k : Space3 => cis ⟪k,z⟫_ℝ) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).comp
        (continuous_id.inner continuous_const))
    apply hd.norm.mono' (hPhase.aestronglyMeasurable.mul hd.aestronglyMeasurable)
    exact .of_forall fun k => (hgNorm z k).le
  constructor
  · rw [angularInverse_integral, norm_mul, Complex.norm_real]
    calc
      ‖radialAngularFactor‖ * ‖∫ k, g x k‖ ≤ ‖radialAngularFactor‖ * (∫ k, f k) := by
        refine mul_le_mul_of_nonneg_left
          ((norm_integral_le_integral_norm (g x)).trans ?_) (norm_nonneg _)
        simpa only [hgNorm] using integral_mono hd.norm hf hWeight
      _ ≤ ‖radialAngularFactor‖ * (C * D) := by
        refine mul_le_mul_of_nonneg_left (hInt.trans ?_) (norm_nonneg _)
        exact le_mul_of_one_le_left hD ((by norm_num : (1 : ℝ) ≤ 2).trans hC)
      _ ≤ K := hK
  · have hDiff (k : Space3) : ‖g x k - g y k‖ ≤ (min 1 ‖x-y‖ * C) * f k := by
      dsimp only [g]
      rw [← sub_mul, norm_mul]
      by_cases hxy : ‖x-y‖ ≤ 1
      · rw [min_eq_right hxy, mul_assoc]
        have hPhase : ‖cis ⟪k,x⟫_ℝ - cis ⟪k,y⟫_ℝ‖ ≤ ‖k‖ * ‖x-y‖ := by
          refine (phase_sub_le _ _).trans ?_
          rw [← inner_sub_right]
          exact abs_real_inner_le_norm _ _
        calc
          ‖cis ⟪k,x⟫_ℝ - cis ⟪k,y⟫_ℝ‖ * ‖d k‖ ≤ (‖k‖ * ‖x-y‖) * ‖d k‖ :=
            mul_le_mul_of_nonneg_right hPhase (norm_nonneg _)
          _ = ‖x-y‖ * (‖k‖ * ‖d k‖) := by ring
          _ ≤ ‖x-y‖ * (C * f k) := mul_le_mul_of_nonneg_left (hMoment k) (norm_nonneg _)
      · rw [min_eq_left (le_of_not_ge hxy), one_mul]
        have hPhase : ‖cis ⟪k,x⟫_ℝ - cis ⟪k,y⟫_ℝ‖ ≤ 2 := by
          simpa only [phase_norm, one_add_one_eq_two] using norm_sub_le (cis ⟪k,x⟫_ℝ) (cis ⟪k,y⟫_ℝ)
        exact (mul_le_mul_of_nonneg_right hPhase (norm_nonneg _)).trans
          (mul_le_mul hC (hWeight k) (norm_nonneg _) (zero_le_two.trans hC))
    have hMin : 0 ≤ min 1 ‖x-y‖ := le_min zero_le_one (norm_nonneg _)
    rw [angularInverse_integral, angularInverse_integral, ← mul_sub]
    change ‖(radialAngularFactor : ℂ) * ((∫ k, g x k) - ∫ k, g y k)‖ ≤ _
    rw [← integral_sub (hg x) (hg y), norm_mul, Complex.norm_real]
    calc
      ‖radialAngularFactor‖ * ‖∫ k, g x k - g y k‖ ≤
          ‖radialAngularFactor‖ * (∫ k, (min 1 ‖x-y‖ * C) * f k) := by
        exact mul_le_mul_of_nonneg_left
          ((norm_integral_le_integral_norm _).trans
            (integral_mono ((hg x).sub (hg y)).norm (hf.const_mul _) hDiff)) (norm_nonneg _)
      _ ≤ ‖radialAngularFactor‖ * ((min 1 ‖x-y‖ * C) * D) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hInt (mul_nonneg hMin (zero_le_two.trans hC))) (norm_nonneg _)
      _ = (‖radialAngularFactor‖ * (C * D)) * min 1 ‖x-y‖ := by ring
      _ ≤ K * min 1 ‖x-y‖ := mul_le_mul_of_nonneg_right hK hMin

end QG.Scalar.Fields
