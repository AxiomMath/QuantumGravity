import QG.Scalar.Measurements.Stations.Waves.StationWaveAverage
import QG.Scalar.BlackHoles.Records.Outgoing.DialTails

/-! Uniform Fourier decay for the normalized time tests. -/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

open private intervalCoeff_derivative from QG.Scalar.BlackHoles.Records.Outgoing.DialTails

set_option autoImplicit false

theorem stationWaveTestDecay {l : ℝ} (hl : 0 < l) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {K : Set ℝ}, K ⊆ Ioo 0 l →
    ∀ {φ : ℝ → ℝ}, StationWaveTimeTest l K 1 1 n φ →
    ∀ j : ℤ, (1+|(j:ℝ)|)^n * ‖fourierCoeffOn hl (fun t => (φ t : ℂ)) j‖ ≤ C := by
  let B := max 1 (l / Real.pi)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B^n, pow_nonneg (zero_le_one.trans hB) n, ?_⟩
  intro K hK φ hφ j
  let F (i : ℕ) (t : ℝ) : ℂ := Complex.ofReal (iteratedDeriv i φ t)
  have hBase : F 0 = fun t => (φ t : ℂ) := by
    funext t
    simp only [F, iteratedDeriv_zero]
  rw [← hBase]
  have hCoeff (i : ℕ) (hi : i ≤ n) : ‖fourierCoeffOn hl (F i) j‖ ≤ 1 := by
    have hPoint : ∀ t ∈ uIoc (0:ℝ) l, ‖fourier (-j) (t : AddCircle l) • F i t‖ ≤ 1 := by
      intro t ht
      rw [uIoc_of_le hl.le] at ht
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      simpa only [F, Complex.norm_real, Real.norm_eq_abs, one_pow, one_mul] using
        hφ.bound t ⟨ht.1.le, ht.2⟩ i hi
    have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const hPoint
    rw [sub_zero, abs_of_pos hl, one_mul] at hIntegral
    rw [fourierCoeffOn_eq_integral, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hIntegral (by positivity)).trans_eq
      (div_mul_cancel₀ 1 hl.ne')
  by_cases hj : j = 0
  · subst j
    simp only [Int.cast_zero, abs_zero, add_zero, one_pow, one_mul]
    exact (hCoeff 0 (Nat.zero_le _)).trans (one_le_pow₀ hB)
  · let p : ℂ := 2 * Real.pi * Complex.I * (j : ℂ) / l
    have hEndpoint (i : ℕ) (t : ℝ) (ht : t ∉ Ioo (0:ℝ) l) : F i t = 0 := by
      have hZero : φ =ᶠ[𝓝 t] (0 : ℝ → ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hs => ht (hK (hφ.support hs)))
      simp only [F, hZero.iteratedDeriv_eq i, iteratedDeriv_const_zero, Complex.ofReal_zero]
    have hStep (i : ℕ) : fourierCoeffOn hl (F (i+1)) j = p * fourierCoeffOn hl (F i) j := by
      have hD (t : ℝ) : HasDerivAt (F i) (F (i+1) t) t := by
        have h := (hφ.smooth.differentiable_iteratedDeriv i
          (by exact_mod_cast ENat.natCast_lt_top i) t).hasDerivAt
        simpa only [Function.comp_apply, F, iteratedDeriv_succ] using h.ofReal_comp
      have hCont : Continuous (F (i+1)) :=
        Complex.continuous_ofReal.comp (hφ.smooth.continuous_iteratedDeriv (i+1) (by simp))
      have hEnds : F i l = F i 0 := by
        rw [hEndpoint i l (fun ht => lt_irrefl _ ht.2), hEndpoint i 0 (fun ht => lt_irrefl _ ht.1)]
      simpa only [p, Complex.ofReal_zero, sub_zero] using
        intervalCoeff_derivative hl hD hCont hEnds j
    have hPower (i : ℕ) : fourierCoeffOn hl (F i) j = p^i * fourierCoeffOn hl (F 0) j := by
      induction i with
      | zero => rw [pow_zero, one_mul]
      | succ i ih => rw [hStep, ih, pow_succ', mul_assoc]
    have hpNorm : ‖p‖ = 2 * Real.pi * |(j:ℝ)| / l := by
      norm_num [p, norm_div, norm_mul, Complex.norm_real, Complex.norm_intCast,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hl.le]
    have hAbs : (1 : ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have hCompare : 1 + |(j:ℝ)| ≤ B * ‖p‖ := by
      calc
        _ ≤ 2 * |(j:ℝ)| := by linarith
        _ = (l / Real.pi) * ‖p‖ := by
          rw [hpNorm]
          field_simp [Real.pi_ne_zero, hl.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    calc
      _ ≤ (B * ‖p‖)^n * ‖fourierCoeffOn hl (F 0) j‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hCompare n) (norm_nonneg _)
      _ = B^n * ‖fourierCoeffOn hl (F n) j‖ := by
        rw [mul_pow, mul_assoc, hPower n, norm_mul, norm_pow]
      _ ≤ B^n := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hCoeff n le_rfl) (pow_nonneg (zero_le_one.trans hB) n)

end QG.Scalar.Measurements.Stations
