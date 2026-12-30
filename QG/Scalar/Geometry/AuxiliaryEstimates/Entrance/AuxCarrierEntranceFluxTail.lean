import QG.Geometry.Constraints.NewtonPotential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Weighted convolution estimate for the differentiated Green kernel. -/

noncomputable section
open Metric Set MeasureTheory Filter QG.ScalarModel

namespace QG.Scalar.Geometry.AuxiliaryPrice

private def nearKernel (R : ℝ) : Function3 :=
  (ball (0 : Space3) R).indicator (fun y => (‖y‖ ^ 2)⁻¹)

private def farKernel (R : ℝ) : Function3 :=
  (ball (0 : Space3) R)ᶜ.indicator (fun y => (‖y‖ ^ 4)⁻¹)

private def radialConstant : ℝ := 3 * (volume : Measure Space3).real (ball 0 1)

private theorem nearKernel_integral {R : ℝ} (hR : 0 < R) :
    Integrable (nearKernel R) ∧ (∫ y, nearKernel R y) = radialConstant * R := by
  have he : nearKernel R = fun y : Space3 =>
      (Iio R).indicator (fun s => (s ^ 2)⁻¹) ‖y‖ := by
    funext y
    simp [nearKernel, Set.indicator, mem_ball, dist_zero_right]
  have hf :
      (fun y : ℝ => y ^ (Module.finrank ℝ Space3 - 1) • (Iio R).indicator (fun s => (s ^ 2)⁻¹) y)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] (Iio R).indicator (fun _ => 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp : 0 < y := hy
    by_cases h : y < R
    · simp only [Space3, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul,
        indicator_of_mem (show y ∈ Iio R from h)]
      exact mul_inv_cancel₀ (pow_ne_zero _ hp.ne')
    · simp only [indicator_of_notMem (show y ∉ Iio R from h), smul_zero]
  constructor
  · rw [he, integrable_fun_norm_addHaar volume, IntegrableOn, integrable_congr hf]
    rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    exact integrableOn_const measure_Ioo_lt_top.ne
  · rw [he, integral_fun_norm_addHaar volume, integral_congr_ae hf,
      integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi]
    simp [radialConstant, Space3, hR.le]
    ring

private theorem farKernel_integral {R : ℝ} (hR : 0 < R) :
    Integrable (farKernel R) ∧ (∫ y, farKernel R y) = radialConstant / R := by
  have he : farKernel R = fun y : Space3 =>
      (Ici R).indicator (fun s => (s ^ 4)⁻¹) ‖y‖ := by
    funext y
    simp [farKernel, Set.indicator, mem_ball, dist_zero_right, not_lt]
  have hf :
      (fun y : ℝ => y ^ (Module.finrank ℝ Space3 - 1) • (Ici R).indicator (fun s => (s ^ 4)⁻¹) y)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] (Ici R).indicator (fun y => y ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp : 0 < y := hy
    by_cases h : R ≤ y
    · simp only [Space3, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul,
        indicator_of_mem (show y ∈ Ici R from h)]
      rw [Real.rpow_neg hp.le, Real.rpow_two]
      field_simp
    · simp only [indicator_of_notMem (show y ∉ Ici R from h), smul_zero]
  have hInter : Ici R ∩ Ioi (0 : ℝ) = Ici R :=
    inter_eq_left.mpr fun y hy => hR.trans_le hy
  constructor
  · rw [he, integrable_fun_norm_addHaar volume, IntegrableOn, integrable_congr hf]
    rw [integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ici, hInter]
    change IntegrableOn _ (Ici R)
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  · rw [he, integral_fun_norm_addHaar volume, integral_congr_ae hf,
      integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hInter,
      integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by norm_num) hR]
    norm_num [radialConstant, Space3, div_eq_mul_inv, Real.rpow_neg_one]
    ring

/-- In three dimensions a measurable kernel of order (|x|^{-2})
convolved with a measurable flux of order (|x|^{-2}) is well defined
absolutely and is bounded by (C/|x|). This estimate allows the divergence
load to be kept under a first derivative of the Green kernel. -/
theorem derivative_newton_tail {K F : Function3} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hKm : Measurable K) (hFm : Measurable F)
    (hK : ∀ y, ‖K y‖ ≤ C * (‖y‖ ^ 2)⁻¹)
    (hF : ∀ᵐ y ∂volume, ‖F y‖ ≤ D * (‖y‖ ^ 2)⁻¹)
    (x : Space3) (hx : 0 < ‖x‖) :
    Integrable (fun y => K (x-y) * F y) ∧
      ‖∫ y, K (x-y) * F y‖ ≤ (6 * radialConstant * C * D) / ‖x‖ := by
  let R := ‖x‖ / 2
  have hR : 0 < R := half_pos hx
  obtain ⟨hNear,intNear⟩ := nearKernel_integral hR
  obtain ⟨hFar,intFar⟩ := farKernel_integral hR
  have hPres := (volume : Measure Space3).measurePreserving_sub_left x
  have hNear' : Integrable (fun y => nearKernel R (x-y)) :=
    hPres.integrable_comp_of_integrable hNear
  have hFar' : Integrable (fun y => farKernel R (x-y)) :=
    hPres.integrable_comp_of_integrable hFar
  let N : Function3 := fun y => nearKernel R (x-y) + nearKernel R y
  let G : Function3 := fun y => farKernel R (x-y) + farKernel R y
  let M : Function3 := fun y => (C * D) * ((R ^ 2)⁻¹ * N y + (1 / 2 : ℝ) * G y)
  have hN : Integrable N := hNear'.add hNear
  have hG : Integrable G := hFar'.add hFar
  have hM : Integrable M := ((hN.const_mul _).add (hG.const_mul _)).const_mul _
  have intN : (∫ y, N y) = 2 * radialConstant * R := by
    have hInt : (∫ y, nearKernel R (x-y)) = ∫ y, nearKernel R y :=
      hPres.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (nearKernel R)
    rw [show N = fun y => nearKernel R (x-y) + nearKernel R y from rfl,
      integral_add hNear' hNear, hInt, intNear]
    ring
  have intG : (∫ y, G y) = 2 * radialConstant / R := by
    have hInt : (∫ y, farKernel R (x-y)) = ∫ y, farKernel R y :=
      hPres.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (farKernel R)
    rw [show G = fun y => farKernel R (x-y) + farKernel R y from rfl,
      integral_add hFar' hFar, hInt, intFar]
    ring
  have near_nonneg (y : Space3) : 0 ≤ nearKernel R y :=
    indicator_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) y
  have far_nonneg (y : Space3) : 0 ≤ farKernel R y :=
    indicator_nonneg (fun _ _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) y
  have hMajor : ∀ᵐ y ∂volume, ‖K (x-y) * F y‖ ≤ M y := by
    filter_upwards [hF] with y hy
    rw [norm_mul]
    refine (mul_le_mul (hK (x-y)) hy (norm_nonneg _) (by positivity)).trans ?_
    have hxy : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (x-y) y
    have hProd : (‖x-y‖ ^ 2)⁻¹ * (‖y‖ ^ 2)⁻¹ ≤ (R ^ 2)⁻¹ * N y + (1/2 : ℝ) * G y := by
      by_cases h₁ : ‖x-y‖ < R
      · have h₂ : R ≤ ‖y‖ := by dsimp [R] at h₁ ⊢; linarith
        have he : nearKernel R (x-y) = (‖x-y‖ ^ 2)⁻¹ := by
          rw [nearKernel, indicator_of_mem (mem_ball_zero_iff.mpr h₁)]
        calc
          _ ≤ (‖x-y‖ ^ 2)⁻¹ * (R ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (inv_anti₀ (pow_pos hR _) (pow_le_pow_left₀ hR.le h₂ _)) (by positivity)
          _ = (R ^ 2)⁻¹ * nearKernel R (x-y) := by rw [he, mul_comm]
          _ ≤ _ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (near_nonneg y)) (by positivity)).trans
            (le_add_of_nonneg_right (mul_nonneg (by norm_num) (add_nonneg (far_nonneg _) (far_nonneg _))))
      · have h₁' := le_of_not_gt h₁
        by_cases h₂ : ‖y‖ < R
        · have he : nearKernel R y = (‖y‖ ^ 2)⁻¹ := by
            rw [nearKernel, indicator_of_mem (mem_ball_zero_iff.mpr h₂)]
          calc
            _ ≤ (R ^ 2)⁻¹ * (‖y‖ ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (inv_anti₀ (pow_pos hR _) (pow_le_pow_left₀ hR.le h₁' _)) (by positivity)
            _ = (R ^ 2)⁻¹ * nearKernel R y := by rw [he]
            _ ≤ _ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (near_nonneg _)) (by positivity)).trans
              (le_add_of_nonneg_right (mul_nonneg (by norm_num) (add_nonneg (far_nonneg _) (far_nonneg _))))
        · have he₁ : farKernel R (x-y) = (‖x-y‖ ^ 4)⁻¹ := by
            rw [farKernel, indicator_of_mem (show x-y ∈ (ball (0 : Space3) R)ᶜ from
              fun h => h₁ (mem_ball_zero_iff.mp h))]
          have he₂ : farKernel R y = (‖y‖ ^ 4)⁻¹ := by
            rw [farKernel, indicator_of_mem (show y ∈ (ball (0 : Space3) R)ᶜ from
              fun h => h₂ (mem_ball_zero_iff.mp h))]
          have hq (s : ℝ) : ((s ^ 2)⁻¹) ^ 2 = (s ^ 4)⁻¹ := by
            rw [← inv_pow, ← pow_mul]
            norm_num
          have hsq := sq_nonneg ((‖x-y‖ ^ 2)⁻¹ - (‖y‖ ^ 2)⁻¹)
          change _ ≤ (R ^ 2)⁻¹ * N y + (1 / 2 : ℝ) *
            (farKernel R (x-y) + farKernel R y)
          rw [he₁, he₂, ← hq, ← hq]
          have hNt : 0 ≤ (R ^ 2)⁻¹ * N y := mul_nonneg (by positivity)
            (add_nonneg (near_nonneg _) (near_nonneg _))
          nlinarith only [hsq, hNt]
    change _ ≤ (C * D) * _
    rw [show C * (‖x-y‖ ^ 2)⁻¹ * (D * (‖y‖ ^ 2)⁻¹) =
      (C*D) * ((‖x-y‖ ^ 2)⁻¹ * (‖y‖ ^ 2)⁻¹) by ring]
    exact mul_le_mul_of_nonneg_left hProd (mul_nonneg hC hD)
  have hmeas : AEStronglyMeasurable (fun y => K (x-y) * F y) volume :=
    (hKm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hFm.aestronglyMeasurable
  refine ⟨hM.mono' hmeas hMajor, (norm_integral_le_of_norm_le hM hMajor).trans_eq ?_⟩
  rw [show M = fun y => (C * D) * ((R ^ 2)⁻¹ * N y + (1 / 2 : ℝ) * G y) from rfl,
    integral_const_mul, integral_add (hN.const_mul _) (hG.const_mul _),
    integral_const_mul, integral_const_mul, intN, intG]
  dsimp only [R]
  field_simp
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
