import QG.Scalar.Measurements.Stations.Waves.StationWavePeak
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private stationWavePeak_second_nonpos from QG.Scalar.Measurements.Stations.Waves.StationWavePeak

/-- A radial residual bound gives a pointwise estimate from the integral majorant. -/
theorem stationWaveBarrier {b d a K : ℝ} (hb : 0 < b) (hd : b < d)
    (ha : 0 < a) (hK : 0 ≤ K) {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 d)) (h₀ : f 0 = 0)
    (hg : ContinuousOn g (Icc 0 d)) (hfg : ∀ x ∈ Icc 0 d, ‖f x‖ ≤ g x)
    (he : ∀ x ∈ Ioo (0:ℝ) d, DifferentiableAt ℝ f x ∧
      DifferentiableAt ℝ (deriv f) x ∧
      ‖x^2 • deriv (deriv f) x - a • f x‖ ≤ x^2 * (K * g x))
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) b) :
    ‖f r‖ ≤ ((d-b)⁻¹+d*K) * ∫ x in (0:ℝ)..d, g x := by
  have hd₀ : 0 < d := hb.trans hd
  have hg₀ (x : ℝ) (hx : x ∈ Icc (0:ℝ) d) : 0 ≤ g x := (norm_nonneg _).trans (hfg x hx)
  let J := ∫ x in (0:ℝ)..d, g x
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hd₀.le hg₀
  by_cases hzero : ‖f r‖ = 0
  · rw [hzero]
    exact mul_nonneg
      (add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hd.le)) (mul_nonneg hd₀.le hK)) hJ
  have hrNorm : 0 < ‖f r‖ := lt_of_le_of_ne (norm_nonneg _) (fun h => hzero h.symm)
  have hgBound {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d) :
      (∫ x in s..t, g x) ≤ J :=
    intervalIntegral.integral_mono_interval hs hst ht
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all volume (fun x hx => hg₀ x (Ioc_subset_Icc_self hx))))
      (hg.intervalIntegrable_of_Icc hd₀.le)
  let H (s : ℝ) := ∫ x in s..d, K * g x
  let G (s : ℝ) := ∫ x in (0:ℝ)..s, H x
  have hForcing : ContinuousOn (fun x => K * g x) (Icc (0:ℝ) d) :=
    continuousOn_const.mul hg
  have hHCont : ContinuousOn H (Icc (0:ℝ) d) := by
    simpa only [uIcc_of_le hd₀.le] using
      intervalIntegral.continuousOn_primitive_interval_left (a := (0:ℝ)) (b := d)
        (f := fun x => K * g x)
        (by simpa only [uIcc_of_le hd₀.le] using hForcing.integrableOn_Icc)
  have hGCont : ContinuousOn G (Icc (0:ℝ) d) := by
    simpa only [uIcc_of_le hd₀.le] using
      intervalIntegral.continuousOn_primitive_interval (a := (0:ℝ)) (b := d)
        (f := H) (by simpa only [uIcc_of_le hd₀.le] using hHCont.integrableOn_Icc)
  have hHNonneg (s : ℝ) (hs : s ∈ Icc (0:ℝ) d) : 0 ≤ H s :=
    intervalIntegral.integral_nonneg hs.2
      (fun x hx => mul_nonneg hK (hg₀ x ⟨hs.1.trans hx.1, hx.2⟩))
  have hHBound (s : ℝ) (hs : s ∈ Icc (0:ℝ) d) : H s ≤ K * J := by
    dsimp only [H]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hgBound hs.1 hs.2 le_rfl) hK
  have hGNonneg (s : ℝ) (hs : s ∈ Icc (0:ℝ) d) : 0 ≤ G s :=
    intervalIntegral.integral_nonneg hs.1
      (fun x hx => hHNonneg x ⟨hx.1, hx.2.trans hs.2⟩)
  have hrClosed : r ∈ Icc (0:ℝ) d := ⟨hr.1.le, hr.2.le.trans hd.le⟩
  have hGBound : G r ≤ d * (K * J) := by
    calc
      G r ≤ ∫ x in (0:ℝ)..r, K * J :=
        intervalIntegral.integral_mono_on hrClosed.1
          ((hHCont.mono (Icc_subset_Icc le_rfl hrClosed.2)).intervalIntegrable_of_Icc hrClosed.1)
          intervalIntegrable_const (fun x hx => hHBound x ⟨hx.1, hx.2.trans hrClosed.2⟩)
      _ = r * (K * J) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ d * (K * J) := mul_le_mul_of_nonneg_right hrClosed.2 (mul_nonneg hK hJ)
  have hHDeriv (s : ℝ) (hs : s ∈ Ioo (0:ℝ) d) : HasDerivAt H (-(K * g s)) s :=
    intervalIntegral.integral_hasDerivAt_left
      ((hForcing.mono (Icc_subset_Icc hs.1.le le_rfl)).intervalIntegrable_of_Icc hs.2.le)
      ((hForcing.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hForcing.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hGDeriv (s : ℝ) (hs : s ∈ Ioo (0:ℝ) d) : HasDerivAt G (H s) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((hHCont.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      ((hHCont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hHCont.continuousAt (Icc_mem_nhds hs.1 hs.2))
  let c : ℂ := conj (f r) / (‖f r‖ : ℂ)
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c)
  have hUnit : ‖c‖ = 1 := by
    dsimp only [c]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hrNorm.le,
      div_self hrNorm.ne']
  have hLBound (v : ℂ) : L v ≤ ‖v‖ := by
    change (c * v).re ≤ ‖v‖
    simpa only [norm_mul, hUnit, one_mul] using Complex.re_le_norm (c * v)
  have hTouch : L (f r) = ‖f r‖ := by
    change ((conj (f r) / (‖f r‖ : ℂ)) * f r).re = ‖f r‖
    rw [div_mul_eq_mul_div, Complex.conj_mul', Complex.div_ofReal_re,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    exact (div_eq_iff hrNorm.ne').mpr (pow_two ‖f r‖)
  let U (s : ℝ) := L (f s) - G s
  let U' (s : ℝ) := L (deriv f s) - H s
  have hUCont : ContinuousOn U (Icc (0:ℝ) d) :=
    (L.continuous.comp_continuousOn hc).sub hGCont
  have hUZero : U 0 = 0 := by simp [U, G, h₀]
  have hFirst (s : ℝ) (hs : s ∈ Ioo (0:ℝ) d) : HasDerivAt U (U' s) s :=
    (L.hasFDerivAt.comp_hasDerivAt s (he s hs).1.hasDerivAt).sub (hGDeriv s hs)
  have hEndpoint (t : ℝ) (ht : t ∈ Icc b d) : U r ≤ g t := by
    by_contra! hfail
    have htClosed : t ∈ Icc (0:ℝ) d := ⟨hb.le.trans ht.1, ht.2⟩
    have hrIn : r ∈ Icc (0:ℝ) t := ⟨hr.1.le, hr.2.le.trans ht.1⟩
    obtain ⟨y, hy, hyMax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hrIn⟩
      (hUCont.mono (Icc_subset_Icc le_rfl ht.2))
    have hyGreater : g t < U y := hfail.trans_le (hyMax hrIn)
    have hyPositive : 0 < U y := (hg₀ t htClosed).trans_lt hyGreater
    have hyOpen : y ∈ Ioo (0:ℝ) t := by
      refine ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩
      · intro hEq
        subst y
        rw [hUZero] at hyPositive
        exact (lt_irrefl 0) hyPositive
      · intro hEq
        subst y
        have hLt := hLBound (f t)
        have hGt := hGNonneg t htClosed
        dsimp only [U] at hyGreater
        linarith only [hyGreater, hLt, hGt, hfg t htClosed]
    have hyD : y ∈ Ioo (0:ℝ) d := ⟨hyOpen.1, hyOpen.2.trans_le ht.2⟩
    have hyL : 0 < L (f y) := by
      dsimp only [U] at hyPositive
      linarith only [hyPositive, hGNonneg y (Ioo_subset_Icc_self hyD)]
    have hyLocal := hyMax.isLocalMax (Icc_mem_nhds hyOpen.1 hyOpen.2)
    have hSecond : HasDerivAt U'
        (L (deriv (deriv f) y) - -(K * g y)) y :=
      (L.hasFDerivAt.comp_hasDerivAt y (he y hyD).2.1.hasDerivAt).sub (hHDeriv y hyD)
    have hEvent : deriv U =ᶠ[𝓝 y] U' := by
      filter_upwards [Ioo_mem_nhds hyD.1 hyD.2] with s hs
      exact (hFirst s hs).deriv
    have hSecondBound : L (deriv (deriv f) y) - -(K * g y) ≤ 0 := by
      rw [← hSecond.deriv, ← hEvent.deriv_eq]
      exact stationWavePeak_second_nonpos hyLocal (hFirst y hyD).differentiableAt
    have hResidual := hLBound (a • f y - y^2 • deriv (deriv f) y)
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, norm_sub_rev] at hResidual
    have hResidualBound := hResidual.trans (he y hyD).2.2
    have hScaled := mul_le_mul_of_nonneg_left hSecondBound (sq_nonneg y)
    nlinarith only [hResidualBound, hScaled, mul_pos ha hyL]
  have hAverage : U r ≤ (d-b)⁻¹ * J := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hd.le intervalIntegrable_const
      ((hg.mono (Icc_subset_Icc hb.le le_rfl)).intervalIntegrable_of_Icc hd.le) hEndpoint
    have htotal := hmono.trans (hgBound hb.le hd.le le_rfl)
    rw [intervalIntegral.integral_const, smul_eq_mul] at htotal
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (sub_pos.mpr hd)).2 (by simpa only [mul_comm] using htotal)
  calc
    ‖f r‖ = U r + G r := by simp [U, hTouch]
    _ ≤ (d-b)⁻¹ * J + d * (K * J) := add_le_add hAverage hGBound
    _ = ((d-b)⁻¹ + d*K) * J := by ring

end QG.Scalar.Measurements.Stations
