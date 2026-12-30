import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingInfraredCut

/-! An inverse-square estimate for spatially cut off, Fourier-gapped scalar tests. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped SchwartzMap
open QG.ScalarModel (Space3 Test)
open QG.Boson.Labels

namespace QG.Scalar.Binding.PressureFillingInverseSquareCut

open private ball_volume_real schwartz_sq_integrable spatialCut_fourier_sq_le fourierFactor_sq
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingInfraredCut

private theorem inverseSquare_integrableOn {R : ℝ} :
    IntegrableOn (fun k : Space3 => ‖k‖⁻¹ ^ (2 : ℕ)) (ball 0 R) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
    (by simp [Space3]) (by norm_num [Space3]) (Eventually.of_forall fun k => ?_) (by fun_prop)
  rw [Real.norm_of_nonneg (sq_nonneg _), one_mul, Real.rpow_neg_eq_inv_rpow, Real.rpow_two]

private theorem inverseSquare_integral {R : ℝ} (hR : 0 ≤ R) :
    (∫ k : Space3 in ball 0 R, ‖k‖⁻¹ ^ (2 : ℕ)) = 4 * Real.pi * R := by
  let f : ℝ → ℝ := (Iio R).indicator (fun r => r⁻¹ ^ (2 : ℕ))
  have hball : (fun k : Space3 => f ‖k‖) =
      (ball (0 : Space3) R).indicator (fun k => ‖k‖⁻¹ ^ (2 : ℕ)) := by
    funext k
    by_cases hk : ‖k‖ < R <;> simp [f, mem_ball, dist_zero_right, hk]
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hrad :
      (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ Space3 - 1) • f r) =
        ∫ r in Ioi (0 : ℝ), (Iio R).indicator (fun _ => (1 : ℝ)) r := by
    refine setIntegral_congr_ae measurableSet_Ioi (ae_of_all _ fun r hr => ?_)
    have hr₀ : r ≠ 0 := (mem_Ioi.mp hr).ne'
    by_cases h : r < R
    · simp only [f, hdim, Nat.reduceSubDiff, indicator_of_mem (mem_Iio.mpr h), smul_eq_mul]
      rw [← mul_pow, mul_inv_cancel₀ hr₀, one_pow]
    · simp [f, show r ∉ Iio R from h]
  have hvolume : (Module.finrank ℝ Space3 : ℝ) * volume.real (ball (0 : Space3) 1) =
      4 * Real.pi := by
    rw [hdim, ball_volume_real zero_le_one]
    push_cast
    ring
  have hinter : Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R := rfl
  rw [← integral_indicator measurableSet_ball, ← hball, integral_fun_norm_addHaar volume,
    hrad, setIntegral_indicator measurableSet_Iio, hinter, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    hvolume, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_const]
  simp

/-- With a Fourier hole of radius `ε`, a spatial cutoff bounded by one in
the ball of radius `L` gives an integrable inverse-square momentum density.
The low-frequency term is bounded by `2 * ε * L³ / (3π)` times the spatial
squared norm. The high-frequency term uses the squared inverse radius.
The measure and Fourier normalization are physical Lebesgue and radian
momentum, respectively. -/
theorem momentum_inverseSquare_cutoff_bound (p χ : Test) {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hhole : ∀ k : Space3, ‖k‖ < ε → transformSchwartz p k = 0)
    (hχ : ∀ x, ‖χ x‖ ≤ 1) (hsupp : Function.support (⇑χ) ⊆ ball (0 : Space3) L) :
    let F := transformSchwartz (p - SchwartzMap.smulLeftCLM ℝ (⇑χ) p)
    Integrable (fun k => ‖k‖⁻¹ ^ 2 * ‖F k‖ ^ 2) ∧
      (∫ k, ‖k‖⁻¹ ^ 2 * ‖F k‖ ^ 2) ≤
        (2 / (3 * Real.pi)) * ε * L ^ 3 * (∫ x, ‖p x‖ ^ 2) +
          ε⁻¹ ^ 2 * (∫ k, ‖F k‖ ^ 2) := by
  let q := SchwartzMap.smulLeftCLM ℝ (⇑χ) p
  let F := transformSchwartz (p - q)
  let B := ball (0 : Space3) ε
  let w : Space3 → ℝ := fun k => ‖k‖⁻¹ ^ 2 * ‖F k‖ ^ 2
  let A := ((2 * Real.pi) ^ (-3 / 2 : ℝ)) ^ 2 * volume.real (ball (0 : Space3) L) *
    (∫ x, ‖p x‖ ^ 2)
  change Integrable w ∧ _
  have hB : MeasurableSet B := measurableSet_ball
  have hw : Measurable w := by
    dsimp [w]
    exact (continuous_norm.measurable.inv.pow_const 2).mul (F.continuous.norm.measurable.pow_const _)
  have hwn (k : Space3) : 0 ≤ w k := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hlow (k : Space3) (hk : k ∈ B) : w k ≤ ‖k‖⁻¹ ^ 2 * A := by
    have hFk : F k = -transformSchwartz q k := by
      have hk' : ‖k‖ < ε := by simpa [B, mem_ball, dist_zero_right] using hk
      simp [F, map_sub, hhole k hk']
    dsimp [w]
    rw [hFk, norm_neg]
    exact mul_le_mul_of_nonneg_left (spatialCut_fourier_sq_le p χ hχ hsupp k)
      (sq_nonneg _)
  have hhigh (k : Space3) (hk : k ∈ Bᶜ) : w k ≤ ε⁻¹ ^ 2 * ‖F k‖ ^ 2 := by
    have hk' : ε ≤ ‖k‖ := by simpa [B, mem_ball, dist_zero_right] using hk
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hε hk') 2) (sq_nonneg _)
  have hA : IntegrableOn (fun k : Space3 => ‖k‖⁻¹ ^ 2 * A) B :=
    inverseSquare_integrableOn.mul_const A
  have hF : Integrable (fun k => ε⁻¹ ^ 2 * ‖F k‖ ^ 2) :=
    (schwartz_sq_integrable F).const_mul _
  have hI₁ : IntegrableOn w B := hA.mono' hw.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hB] with k hk
        simpa only [Real.norm_of_nonneg (hwn k)] using hlow k hk)
  have hI₂ : IntegrableOn w Bᶜ := hF.integrableOn.mono' hw.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hB.compl] with k hk
        simpa only [Real.norm_of_nonneg (hwn k)] using hhigh k hk)
  have hI : Integrable w := by
    simpa using (integrableOn_union.mpr ⟨hI₁, hI₂⟩ : IntegrableOn w (B ∪ Bᶜ))
  refine ⟨hI, ?_⟩
  change (∫ k, w k) ≤ _
  rw [← integral_add_compl hB hI]
  apply add_le_add
  · calc
      (∫ k in B, w k) ≤ ∫ k in B, ‖k‖⁻¹ ^ 2 * A :=
        setIntegral_mono_on hI₁ hA hB hlow
      _ = (2 / (3 * Real.pi)) * ε * L ^ 3 * (∫ x, ‖p x‖ ^ 2) := by
        rw [integral_mul_const, inverseSquare_integral hε.le]
        dsimp [A]
        rw [ball_volume_real hL, fourierFactor_sq]
        field_simp [Real.pi_ne_zero]
        ring
  · calc
      (∫ k in Bᶜ, w k) ≤ ∫ k in Bᶜ, ε⁻¹ ^ 2 * ‖F k‖ ^ 2 :=
        setIntegral_mono_on hI₂ hF.integrableOn hB.compl hhigh
      _ ≤ ∫ k, ε⁻¹ ^ 2 * ‖F k‖ ^ 2 :=
        setIntegral_le_integral hF (ae_of_all _ fun _ => by positivity)
      _ = _ := integral_const_mul _ _

end QG.Scalar.Binding.PressureFillingInverseSquareCut
