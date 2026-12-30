import QG.Scalar.BlackHoles.Barriers.RadialWaves.RightTailWave
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section

open Complex Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Topology ContDiff

namespace QG.Scalar.Barriers

private theorem rightInverse_limit {k : ℝ} (hk : 0 < k) :
    Tendsto (fun x => rightInverse k (radius x)) atTop (𝓝 0) := by
  have ht := tendsto_inv_atTop_zero.comp (tendsto_radius_atTop.const_mul_atTop hk)
  simpa only [Function.comp_def, rightInverse, ofReal_inv, ofReal_mul, ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp ht

private theorem rightApprox_limit {k : ℝ} (hk : 0 < k) (a s : ℝ) (D : ℕ) :
    Tendsto (fun x => rightApprox k a s D (radius x)) atTop (𝓝 1) := by
  have ht := tendsto_finsetSum (Finset.range (D + 1)) (fun j _ =>
    ((rightInverse_limit hk).pow j).const_mul (rightCoeff k a s j))
  have hsum : (∑ j ∈ Finset.range (D + 1), rightCoeff k a s j * (0 : ℂ) ^ j) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [rightCoeff, rightPair]
    · intro j _ hj
      rw [zero_pow hj, mul_zero]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  rw [hsum] at ht
  exact ht

private theorem rightSlope_limit {k : ℝ} (hk : 0 < k) (a s : ℝ) (D : ℕ) :
    Tendsto (fun x => rightSlope k a s D (radius x)) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum (Finset.range (D + 1)) (fun j _ =>
    ((rightInverse_limit hk).pow (j + 1)).const_mul (-(k : ℂ) * j * rightCoeff k a s j))
  simpa [rightSlope] using ht

private theorem rightSpeed_limit : Tendsto rightSpeed atTop (𝓝 1) := by
  have h := (rightInverse_limit (k := 1) one_pos).const_mul (2 : ℂ)
  have h' := (tendsto_const_nhds (x := (1 : ℂ)) (f := atTop)).sub h
  change Tendsto (fun x => 1 - 2 / (radius x : ℂ)) atTop (𝓝 1)
  simpa only [rightInverse, ofReal_one, one_mul, div_eq_mul_inv, mul_zero, sub_zero] using h'

theorem rightWave_asymptote {k : ℝ} (hk : 0 < k) (a s : ℝ) (D : ℕ) :
    asymptote (rightWave k a s D) k atTop 0 1 := by
  let p (x : ℝ) := cis (-k * x)
  let f (x : ℝ) := rightApprox k a s D (radius x)
  let f₁ (x : ℝ) := rightSlope k a s D (radius x)
  have hp : IsBoundedUnder (· ≤ ·) atTop (norm ∘ p) :=
    isBoundedUnder_of ⟨1, fun x => by simp [p, norm_cis]⟩
  have hf : Tendsto (fun x => f x - 1) atTop (𝓝 0) := by
    simpa only [sub_self] using (rightApprox_limit hk a s D).sub_const 1
  have hSlope : Tendsto (fun x => rightSpeed x * f₁ x - I * k * (f x - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      (rightSpeed_limit.mul (rightSlope_limit hk a s D)).sub (hf.const_mul (I * k))
  have he : (fun x => rightWave k a s D x - (0 : ℂ) * cis (k * x) - 1 * cis (-k * x)) =
      fun x => p x * (f x - 1) := by
    funext x
    simp only [rightWave, p, f, zero_mul, sub_zero, one_mul, mul_sub, mul_one]
  have hd : deriv (fun x => p x * (f x - 1)) =
      fun x => p x * (rightSpeed x * f₁ x - I * k * (f x - 1)) := by
    funext x
    have hh : HasDerivAt f (rightSpeed x * f₁ x) x := by
      have H := (rightApprox_deriv a s D hk.ne' (by linarith [radius_gt x] : radius x ≠ 0)).scomp x
        (hasDerivAt_radius x)
      simpa only [Function.comp_def, rightSpeed, Complex.real_smul, ofReal_sub, ofReal_one,
        ofReal_div, ofReal_ofNat] using H
    have H := ((hasDerivAt_cis (-k) x).mul (hh.sub_const 1)).deriv
    change deriv (fun y => p y * (f y - 1)) x = _ at H
    rw [H]
    simp only [p, ofReal_neg]
    ring
  unfold asymptote
  dsimp only
  rw [he, hd]
  exact ⟨isBoundedUnder_le_mul_tendsto_zero hp hf, isBoundedUnder_le_mul_tendsto_zero hp hSlope⟩

private theorem right_speed_nonneg (x : ℝ) : 0 ≤ 1 - 2 / radius x := by
  have hr := radius_gt x
  have hp : 0 < radius x := by linarith
  exact sub_nonneg.mpr ((div_le_one hp).2 hr.le)

theorem rightWave_residual_norm {k : ℝ} (hk : k ≠ 0) (a s : ℝ) (D : ℕ) (x : ℝ) :
    ‖rightWaveResidual k a s D x‖ = (1 - 2 / radius x) *
      ‖rightRadialOperator k a s (rightApprox k a s D) (radius x)‖ := by
  have hb : rightSpeed x = ↑(1 - 2 / radius x : ℝ) := by
    simp only [rightSpeed, ofReal_sub, ofReal_one, ofReal_div, ofReal_ofNat]
  rw [rightWave_residual_eq hk, norm_mul, norm_mul, norm_cis, one_mul, hb, Complex.norm_real,
    Real.norm_of_nonneg (right_speed_nonneg x)]

private theorem radius_image_right {R : ℝ} (hR : 2 < R) :
    radius '' Ioi (tortoise R) = Ioi R := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    change R < radius x
    simpa only [radius_tortoise hR] using strictMono_radius (show tortoise R < x from hx)
  · intro hr
    have hr' : 2 < r := hR.trans hr
    refine ⟨tortoise r, ?_, radius_tortoise hr'⟩
    apply strictMono_radius.lt_iff_lt.mp
    simpa only [radius_tortoise hR, radius_tortoise hr'] using (mem_Ioi.mp hr)

theorem rightWave_residual_integral {k R Z : ℝ} (hk : 0 < k) (hkmax : k ≤ 3 / 2)
    (hR : 2 < R) (hZ : 0 < Z) (hZR : Z ≤ k * R) (a s : ℝ) (D : ℕ) :
    IntegrableOn (rightWaveResidual k a s D) (Ioi (tortoise R)) ∧
    (∫ x in Ioi (tortoise R), ‖rightWaveResidual k a s D x‖) / k ≤ rightResidualJ a s Z D := by
  let F := rightRadialOperator k a s (rightApprox k a s D)
  let E := rightWaveResidual k a s D
  have hder (x : ℝ) (_ : x ∈ Ioi (tortoise R)) :
      HasDerivWithinAt radius (1 - 2 / radius x) (Ioi (tortoise R)) x :=
    (hasDerivAt_radius x).hasDerivWithinAt
  have hij : InjOn radius (Ioi (tortoise R)) := strictMono_radius.injective.injOn
  have ⟨hF, hB⟩ := right_radial_residual_integral hk hkmax hZ hZR a s D
  have hI := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hij
    (fun r => ‖F r‖)
  have hEq (x : ℝ) : |1 - 2 / radius x| • ‖F (radius x)‖ = ‖E x‖ := by
    rw [rightWave_residual_norm hk.ne', abs_of_nonneg (right_speed_nonneg x), smul_eq_mul]
  rw [radius_image_right hR] at hI
  have hEn := (hI.mp hF.norm).congr_fun (fun x _ => hEq x) measurableSet_Ioi
  have hV : Continuous (radialPotential a (2 * (1 - s ^ 2))) := by
    unfold radialPotential
    have hr : ∀ x, radius x ≠ 0 := fun x => by linarith [radius_gt x]
    exact (continuous_const.sub (continuous_const.div continuous_radius hr)).mul
      ((continuous_const.div (continuous_radius.pow _) (fun x => pow_ne_zero _ (hr x))).add
        (continuous_const.div (continuous_radius.pow _) (fun x => pow_ne_zero _ (hr x))))
  have hG := rightWave_contDiff hk.ne' a s D
  have hG₂ : Continuous (deriv (deriv (rightWave k a s D))) := hG.deriv'.continuous_deriv_one
  have hE : Continuous E := hG₂.sub
    (((Complex.continuous_ofReal.comp hV).sub continuous_const).mul hG.continuous)
  refine ⟨(integrable_norm_iff hE.aestronglyMeasurable).mp hEn, ?_⟩
  have hJ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hij (fun r => ‖F r‖)
  rw [radius_image_right hR, setIntegral_congr_fun measurableSet_Ioi (fun x _ => hEq x)] at hJ
  rw [← hJ]
  exact hB

end QG.Scalar.Barriers
