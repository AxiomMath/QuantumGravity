import QG.Scalar.BlackHoles.Barriers.RadialWaves.RightTailRadial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section

namespace QG.Scalar.Barriers

open Complex MeasureTheory Set

/-- The integrated residual majorant, with an absolute value also for small truncation orders. -/
def rightResidualJ (a s Z : ℝ) (D : ℕ) : ℝ :=
  2 * rightMajorant a s (D + 1) / Z ^ (D + 1) +
    (2 * (3 / 2 : ℝ) * |rightQuadratic s (D + 1)| * rightMajorant a s D) /
      (((D : ℝ) + 2) * Z ^ (D + 2))

private def rightResidualFormula (k a s : ℝ) (D : ℕ) (r : ℝ) : ℂ :=
  (k : ℂ) ^ 2 *
    (-(2 * I * (↑(D + 1 : ℕ) : ℂ) * rightCoeff k a s (D + 1) * rightInverse k r ^ (D + 2)) -
      (↑(2 * k * rightQuadratic s (D + 1)) : ℂ) * rightCoeff k a s D * rightInverse k r ^ (D + 3))

private theorem rightResidualFormula_measurable (k a s : ℝ) (D : ℕ) :
    Measurable (rightResidualFormula k a s D) := by
  unfold rightResidualFormula rightInverse
  fun_prop

theorem right_radial_residual_norm_le {k r : ℝ} (hk : 0 < k) (hkmax : k ≤ 3 / 2)
    (hr : 0 < r) (a s : ℝ) (D : ℕ) :
    ‖rightRadialOperator k a s (rightApprox k a s D) r‖ / k ≤
      (2 * ((D : ℝ) + 1) * rightMajorant a s (D + 1) / k ^ (D + 1)) * (r ^ (D + 2))⁻¹ +
        (2 * |rightQuadratic s (D + 1)| * rightMajorant a s D / k ^ (D + 1)) * (r ^ (D + 3))⁻¹ := by
  have hx : ‖rightInverse k r‖ = (k * r)⁻¹ := by
    rw [rightInverse, norm_inv, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hk.le hr.le)]
  rw [right_radial_residual a s D hk.ne' hr.ne', norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hk.le]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity))
    hk.le).trans ?_
  have hD : ‖(D : ℂ) + 1‖ = (D : ℝ) + 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [norm_neg, norm_mul, norm_pow, Complex.norm_two, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk.le,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hx, Nat.cast_add, Nat.cast_one, hD]
  have h₀ := right_coeff_norm_le hk.le hkmax a s (D + 1)
  have h₁ := right_coeff_norm_le hk.le hkmax a s D
  calc
    _ ≤ (k ^ 2 * (2 * ((D : ℝ) + 1) * rightMajorant a s (D + 1) * ((k * r)⁻¹) ^ (D + 2) +
        2 * k * |rightQuadratic s (D + 1)| * rightMajorant a s D * ((k * r)⁻¹) ^ (D + 3))) / k := by
      gcongr
    _ = _ := by
      simp only [mul_pow, inv_pow, pow_add]
      field_simp

private theorem right_integral_inverse_power {R : ℝ} (hR : 0 < R) (n : ℕ) :
    IntegrableOn (fun r : ℝ => (r ^ (n + 2))⁻¹) (Ioi R) ∧
    (∫ r in Ioi R, (r ^ (n + 2))⁻¹) = ((n : ℝ) + 1)⁻¹ * (R ^ (n + 1))⁻¹ := by
  let p : ℝ := -((n + 2 : ℕ) : ℝ)
  have hp : p < -1 := by dsimp [p]; push_cast; linarith
  have he : EqOn (fun r : ℝ => r ^ p) (fun r : ℝ => (r ^ (n + 2))⁻¹) (Ioi R) := by
    intro r hr
    dsimp [p]
    rw [Real.rpow_neg (hR.trans hr).le, Real.rpow_natCast]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hR).congr_fun he measurableSet_Ioi
  refine ⟨hi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt hp hR]
  have hpe : p + 1 = -((n + 1 : ℕ) : ℝ) := by dsimp [p]; push_cast; ring
  rw [hpe, Real.rpow_neg hR.le, Real.rpow_natCast]
  simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one, inv_neg, neg_mul_neg, mul_comm]

theorem right_radial_residual_integral {k R Z : ℝ} (hk : 0 < k) (hkmax : k ≤ 3 / 2)
    (hZ : 0 < Z) (hZR : Z ≤ k * R) (a s : ℝ) (D : ℕ) :
    IntegrableOn (rightRadialOperator k a s (rightApprox k a s D)) (Ioi R) ∧
    (∫ r in Ioi R, ‖rightRadialOperator k a s (rightApprox k a s D) r‖) / k ≤
      rightResidualJ a s Z D := by
  let F := rightRadialOperator k a s (rightApprox k a s D)
  let u := 2 * ((D : ℝ) + 1) * rightMajorant a s (D + 1) / k ^ (D + 1)
  let v := 2 * |rightQuadratic s (D + 1)| * rightMajorant a s D / k ^ (D + 1)
  let G (r : ℝ) := u * (r ^ (D + 2))⁻¹ + v * (r ^ (D + 3))⁻¹
  have hR : 0 < R := pos_of_mul_pos_right (hZ.trans_le hZR) hk.le
  have hG : IntegrableOn G (Ioi R) := by
    exact ((right_integral_inverse_power hR D).1.const_mul u).add
      ((right_integral_inverse_power hR (D + 1)).1.const_mul v)
  have hae : F =ᵐ[volume.restrict (Ioi R)] rightResidualFormula k a s D := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact right_radial_residual a s D hk.ne' (hR.trans hr).ne'
  have hmeas : AEStronglyMeasurable F (volume.restrict (Ioi R)) :=
    (rightResidualFormula_measurable k a s D).aestronglyMeasurable.congr hae.symm
  have hpt : ∀ᵐ r ∂volume.restrict (Ioi R), ‖F r‖ / k ≤ G r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact right_radial_residual_norm_le hk hkmax (hR.trans hr) a s D
  have hFi : IntegrableOn F (Ioi R) := by
    refine (hG.const_mul k).mono' hmeas ?_
    filter_upwards [hpt] with r hr
    linarith [(div_le_iff₀ hk).mp hr]
  refine ⟨hFi, ?_⟩
  rw [← integral_div]
  apply (integral_mono_ae (hFi.norm.div_const k) hG hpt).trans
  have hGint : (∫ r in Ioi R, G r) =
      u * (((D : ℝ) + 1)⁻¹ * (R ^ (D + 1))⁻¹) +
        v * (((D : ℝ) + 2)⁻¹ * (R ^ (D + 2))⁻¹) := by
    unfold G
    rw [integral_add ((right_integral_inverse_power hR D).1.const_mul u)
      ((right_integral_inverse_power hR (D + 1)).1.const_mul v),
      integral_const_mul, integral_const_mul, (right_integral_inverse_power hR D).2,
      (right_integral_inverse_power hR (D + 1)).2]
    push_cast
    ring
  rw [hGint]
  calc
    _ = 2 * rightMajorant a s (D + 1) / (k * R) ^ (D + 1) +
        (2 * k * |rightQuadratic s (D + 1)| * rightMajorant a s D) /
          (((D : ℝ) + 2) * (k * R) ^ (D + 2)) := by
      dsimp [u, v]
      simp only [mul_pow, pow_add]
      field_simp
    _ ≤ rightResidualJ a s Z D := by
      unfold rightResidualJ
      have hM0 := right_majorant_nonneg a s D
      have hM1 := right_majorant_nonneg a s (D + 1)
      gcongr

theorem right_radial_residual_integral_closed {k R Z : ℝ} (hk : 0 < k) (hkmax : k ≤ 3 / 2)
    (hZ : 0 < Z) (hZR : Z ≤ k * R) (a s : ℝ) (D : ℕ) :
    IntegrableOn (rightRadialOperator k a s (rightApprox k a s D)) (Ici R) ∧
    (∫ r in Ici R, ‖rightRadialOperator k a s (rightApprox k a s D) r‖) / k ≤
      rightResidualJ a s Z D := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi, integral_Ici_eq_integral_Ioi]
  exact right_radial_residual_integral hk hkmax hZ hZR a s D

theorem rightResidualJ_eq {a s Z : ℝ} {D : ℕ} (hs : s ^ 2 ≤ ((D + 1 : ℕ) : ℝ) ^ 2) :
    rightResidualJ a s Z D =
      2 * rightMajorant a s (D + 1) / Z ^ (D + 1) +
      (2 * (3 / 2 : ℝ) * rightQuadratic s (D + 1) * rightMajorant a s D) /
        (((D : ℝ) + 2) * Z ^ (D + 2)) := by
  unfold rightResidualJ
  have hq : 0 ≤ rightQuadratic s (D + 1) := sub_nonneg.mpr hs
  rw [abs_of_nonneg hq]

end QG.Scalar.Barriers
