import QG.Scalar.Measurements.Stations.Ward.StationWardWindowCost
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! A uniform square bound for the spacetime integral in the Ward skew test. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWardSkewCost {s l b C : ℝ} (hs : s < l) (hb : 0 < b) (hC : 1 ≤ C) :
    ∃ K > (0:ℝ), ∀ (E Y R G : ℝ × ℝ → ℝ),
    let S := Icc s l ×ˢ Icc (0:ℝ) b
    ContinuousOn E S → ContinuousOn Y S → ContinuousOn R S → ContinuousOn G S →
    (∀ p ∈ S, 0 < p.2 → 0 ≤ E p ∧ 0 ≤ Y p ∧
      (R p)^2 + (G p)^2 ≤ C * E p * Y p) →
    ∀ X I : ℝ, (∀ t ∈ Icc s l, (∫ r in (0:ℝ)..b, E (t,r)) ≤ X) →
    (l-s)^3/6 * I = (∫ t in s..l, ∫ r in (0:ℝ)..b,
      (t-s)*(l-t)*R (t,r) - (l+s-2*t)*G (t,r)) →
    I^2 ≤ K * X * ∫ t in s..l, ∫ r in (0:ℝ)..b, Y (t,r) := by
  let w (t : ℝ) := (t-s)*(l-t)
  let v (t : ℝ) := l+s-2*t
  let k := (l-s)^3/6
  have hw : Continuous w := by
    dsimp [w]
    fun_prop
  have hv : Continuous v := by
    dsimp [v]
    fun_prop
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := s) (b := l)).bddAbove_image
    ((hw.pow 2).add (hv.pow 2)).continuousOn
  let M := max 1 M₀
  let D := M * C
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hD : 0 < D := mul_pos hM (zero_lt_one.trans_le hC)
  have hk : 0 < k := div_pos (pow_pos (sub_pos.mpr hs) _) (by norm_num)
  refine ⟨D * (l-s) / k^2, div_pos (mul_pos hD (sub_pos.mpr hs)) (pow_pos hk _), ?_⟩
  intro E Y R G S hE hY hR hG hPoint X I hX hEq
  let B (p : ℝ × ℝ) := w p.1 * R p - v p.1 * G p
  have hB : ContinuousOn B S :=
    ((hw.comp continuous_fst).continuousOn.mul hR).sub
      ((hv.comp continuous_fst).continuousOn.mul hG)
  let μt := (volume : Measure ℝ).restrict (Ioc s l)
  let μr := (volume : Measure ℝ).restrict (Ioc 0 b)
  let μ := μt.prod μr
  have hμ : μ = (volume : Measure (ℝ × ℝ)).restrict (Ioc s l ×ˢ Ioc 0 b) := by
    dsimp [μ, μt, μr]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hInt {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F S) : Integrable F μ := by
    rw [hμ]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hIter {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F S) :
      (∫ p, F p ∂μ) = ∫ t in s..l, ∫ r in (0:ℝ)..b, F (t,r) := by
    simpa only [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hb.le,
      μt, μr] using integral_prod F (hInt hF)
  have hAE : ∀ᵐ p ∂μ, p ∈ Ioc s l ×ˢ Ioc (0:ℝ) b := by
    rw [hμ]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hNonneg : ∀ᵐ p ∂μ, 0 ≤ E p ∧ 0 ≤ Y p ∧ (R p)^2 + (G p)^2 ≤ C * E p * Y p :=
    hAE.mono fun p hp => hPoint p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩ hp.2.1
  let U (p : ℝ × ℝ) := Real.sqrt (D * E p)
  let V (p : ℝ × ℝ) := Real.sqrt (Y p)
  have hU : ContinuousOn U S := Real.continuous_sqrt.comp_continuousOn (hE.const_mul D)
  have hV : ContinuousOn V S := Real.continuous_sqrt.comp_continuousOn hY
  have hUSq : (fun p => (U p)^2) =ᵐ[μ] fun p => D * E p :=
    hNonneg.mono fun p hp => Real.sq_sqrt (mul_nonneg hD.le hp.1)
  have hVSq : (fun p => (V p)^2) =ᵐ[μ] Y :=
    hNonneg.mono fun p hp => Real.sq_sqrt hp.2.1
  have hPointAbs : ∀ᵐ p ∂μ, |B p| ≤ U p * V p := by
    filter_upwards [hAE, hNonneg] with p hp hP
    have hW : (w p.1)^2 + (v p.1)^2 ≤ M :=
      (hM₀ ⟨p.1, Ioc_subset_Icc_self hp.1, rfl⟩).trans (le_max_right _ _)
    apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hD.le hP.1), Real.sq_sqrt hP.2.1]
    calc
      (B p)^2 ≤ ((w p.1)^2 + (v p.1)^2) * ((R p)^2 + (G p)^2) := by
        dsimp [B]
        nlinarith only [sq_nonneg (w p.1 * G p + v p.1 * R p)]
      _ ≤ M * ((R p)^2 + (G p)^2) :=
        mul_le_mul_of_nonneg_right hW (add_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ M * (C * E p * Y p) := mul_le_mul_of_nonneg_left hP.2.2 hM.le
      _ = (D * E p) * Y p := by simp only [D, mul_assoc]
  have hULp : MemLp U 2 μ :=
    (memLp_two_iff_integrable_sq (hInt hU).aestronglyMeasurable).mpr (hInt (hU.pow 2))
  have hVLp : MemLp V 2 μ :=
    (memLp_two_iff_integrable_sq (hInt hV).aestronglyMeasurable).mpr (hInt (hV.pow 2))
  have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  let e := ∫ p, E p ∂μ
  let y := ∫ p, Y p ∂μ
  have he : 0 ≤ e := integral_nonneg_of_ae (hNonneg.mono fun _ h => h.1)
  have hy : 0 ≤ y := integral_nonneg_of_ae (hNonneg.mono fun _ h => h.2.1)
  have hCS : (∫ p, U p * V p ∂μ) ≤ Real.sqrt (D * e) * Real.sqrt y := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all μ fun p => Real.sqrt_nonneg (D * E p))
      (ae_of_all μ fun p => Real.sqrt_nonneg (Y p)) (hTwo.symm ▸ hULp) (hTwo.symm ▸ hVLp)
    simp only [← Real.sqrt_eq_rpow, Real.rpow_two] at h
    rwa [integral_congr_ae hUSq, integral_congr_ae hVSq, integral_const_mul] at h
  have hAbs : |∫ p, B p ∂μ| ≤ Real.sqrt (D * e) * Real.sqrt y :=
    abs_integral_le_integral_abs.trans
      ((integral_mono_ae (hInt hB.abs) (hInt (hU.mul hV)) hPointAbs).trans hCS)
  have hSigned : k * I = ∫ p, B p ∂μ := by
    rw [hIter hB]
    exact hEq
  have hSq : (k * I)^2 ≤ (D * e) * y := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hD.le he), Real.sq_sqrt hy, ← hSigned] at h
  have hUpper : e ≤ (l-s) * X := by
    change (∫ p, E p ∂μ) ≤ (l-s) * X
    rw [integral_prod E (hInt hE)]
    calc
      _ ≤ ∫ _ : ℝ, X ∂μt := by
        refine integral_mono_ae (hInt hE).integral_prod_left (integrable_const X) ?_
        exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
          simpa only [intervalIntegral.integral_of_le hb.le, μr] using
            hX t (Ioc_subset_Icc_self ht)
      _ = (l-s) * X := by
        rw [integral_const, smul_eq_mul]
        simp only [μt, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hs.le]
  have hFinal : (k * I)^2 ≤ (D * ((l-s) * X)) * y :=
    hSq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUpper hD.le) hy)
  rw [mul_pow, mul_comm (k^2)] at hFinal
  rw [← hIter hY]
  calc
    I^2 ≤ (D * ((l-s) * X)) * y / k^2 := (le_div_iff₀ (pow_pos hk _)).mpr hFinal
    _ = (D * (l-s) / k^2) * X * y := by ring

end QG.Scalar.Measurements.Stations
