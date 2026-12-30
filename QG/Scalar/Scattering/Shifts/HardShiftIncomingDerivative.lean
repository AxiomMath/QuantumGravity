import QG.Scalar.Scattering.Shifts.HardShiftComplexRow
import QG.Scalar.Scattering.Radial.RadialNonstationary

/-! Incoming-energy derivatives of the actual normalized hard-shift density. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private theorem hardShiftJitter_smooth (n : ℕ) : ContDiff ℝ n jitter := by
  unfold jitter jitterBump
  exact ((expNegInvGlue.contDiff (n := n)).comp
    (show ContDiff ℝ n (fun b : ℝ => 1-4*b^2) by fun_prop)).div_const _

theorem hardShiftJitter_deriv_bounded :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b, |deriv jitter b| ≤ K := by
  have hct := (hardShiftJitter_smooth 1).continuous_deriv_one
  let S : Set ℝ := Icc (-1/2) (1/2)
  have hS : IsCompact S := isCompact_Icc
  have hb := (hS.image hct.abs).bddAbove
  obtain ⟨K,hK⟩ := hb
  refine ⟨max K 0, le_max_right _ _, fun b => ?_⟩
  by_cases h : b ∈ S
  · exact (hK (mem_image_of_mem _ h)).trans (le_max_left _ _)
  · have hs : (1/2 : ℝ) < |b| := by
      apply lt_of_not_ge
      intro hb'
      exact h (by simpa only [S, mem_Icc, neg_div] using abs_le.mp hb')
    have hnear : ∀ᶠ y in 𝓝 b, (1/2 : ℝ) < |y| :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hs
    have hz : jitter =ᶠ[𝓝 b] fun _ => 0 :=
      hnear.mono fun _ hy => hardShift_jitter_eq_zero hy.le
    rw [hz.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

/-- The real density whose nonnegative embedding defines
`hardShiftIncomingDensity`, with the outgoing shell and sampled axis fixed. -/
def hardShiftIncomingRealDensity (c : Constants) (k : Shell 3) (i : Fin 2)
    (n₀ : Angle) (e : ℝ) : ℝ :=
  let slope := hardShiftJitterSlope c k
  jitter ((e-hardShiftBaseEnergy k i)/slope)/slope * angular (ratio k) (direction k) n₀

theorem ofReal_hardShiftIncomingRealDensity (c : Constants) (k : Shell 3) (i : Fin 2)
    (n₀ : Angle) (e : ℝ) :
    ENNReal.ofReal (hardShiftIncomingRealDensity c k i n₀ e) =
      hardShiftIncomingDensity c k i (e,n₀) := by
  rw [hardShiftIncomingRealDensity, ENNReal.ofReal_mul'
    (hardShift_angular_nonneg (ratio k) (direction k) n₀)]
  rfl

theorem hasDerivAt_hardShiftIncomingRealDensity (c : Constants) (k : Shell 3) (i : Fin 2)
    (n₀ : Angle) (e : ℝ) :
    let slope := hardShiftJitterSlope c k
    HasDerivAt (hardShiftIncomingRealDensity c k i n₀)
      (deriv jitter ((e-hardShiftBaseEnergy k i)/slope)/slope^2 *
        angular (ratio k) (direction k) n₀) e := by
  let slope := hardShiftJitterSlope c k
  let q := fun z : ℝ => (z-hardShiftBaseEnergy k i)/slope
  have hq : HasDerivAt q (1/slope) e := ((hasDerivAt_id e).sub_const _).div_const slope
  have hJ := (hardShiftJitter_smooth 1).differentiable (by norm_num) (q e)
  have h := (((hJ.hasDerivAt.comp e hq).div_const slope).mul_const
    (angular (ratio k) (direction k) n₀))
  refine h.congr_deriv ?_
  dsimp [q]
  rw [mul_one_div, div_div, ← pow_two]

theorem abs_deriv_hardShiftIncomingRealDensity_le (c : Constants) (k : Shell 3)
    (i : Fin 2) (n₀ : Angle) (e : ℝ) {K s₀ : ℝ}
    (hs₀ : 0 < s₀) (hs : s₀ ≤ hardShiftJitterSlope c k)
    (hK : ∀ b, |deriv jitter b| ≤ K) :
    |deriv (hardShiftIncomingRealDensity c k i n₀) e| ≤
      K/s₀^2 * angular (ratio k) (direction k) n₀ := by
  rw [(hasDerivAt_hardShiftIncomingRealDensity c k i n₀ e).deriv, abs_mul, abs_div,
    abs_of_nonneg (sq_nonneg (hardShiftJitterSlope c k)),
    abs_of_nonneg (hardShift_angular_nonneg _ _ _)]
  apply mul_le_mul_of_nonneg_right _ (hardShift_angular_nonneg _ _ _)
  exact (div_le_div_of_nonneg_right (hK _) (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hK 0)) (sq_pos_of_pos hs₀)
      (pow_le_pow_left₀ hs₀.le hs 2))

/-- On the actual lower window, an outgoing energy floor gives a
polynomial lower bound for the width of the incoming energy density. -/
theorem hardShiftJitterSlope_lower (c : Constants) (k : Shell 3) {ε : ℝ}
    (hε : 0 < ε) (he : ε ≤ energy k) (hc : energy k ≤ c.mass)
    (hr : (energy k/c.mass)^6 ≤ radius k/energy k) :
    ε * (ε/c.mass)^6 / (1 + |Real.log (ε/c.mass)|) ≤ hardShiftJitterSlope c k := by
  have hE := hε.trans_le he
  have hm := hE.trans_le hc
  have hq₀ := div_pos hε hm
  have hq₁ : ε/c.mass ≤ energy k/c.mass := div_le_div_of_nonneg_right he hm.le
  have hq₂ : energy k/c.mass ≤ 1 := (div_le_one hm).mpr hc
  have hlog : logFactor c k ≤ 1 + |Real.log (ε/c.mass)| := by
    unfold logFactor scale
    rw [abs_of_nonpos (Real.log_nonpos (div_nonneg hE.le hm.le) hq₂),
      abs_of_nonpos (Real.log_nonpos hq₀.le (hq₁.trans hq₂))]
    linarith [Real.log_le_log hq₀ hq₁]
  have hr' : energy k*(energy k/c.mass)^6 ≤ radius k := by
    simpa only [mul_comm] using (le_div_iff₀ hE).mp hr
  have hnum : ε * (ε/c.mass)^6 ≤ radius k :=
    (mul_le_mul he (pow_le_pow_left₀ hq₀.le hq₁ 6) (by positivity) hE.le).trans hr'
  unfold hardShiftJitterSlope
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) (by unfold logFactor; positivity) hlog)

open private hasDerivAt_cis_radial from QG.Scalar.Scattering.Radial.RadialNonstationary

private theorem hardShiftIncomingRealDensity_smooth (c : Constants) (k : Shell 3)
    (i : Fin 2) (n₀ : Angle) :
    ContDiff ℝ 1 (hardShiftIncomingRealDensity c k i n₀) := by
  unfold hardShiftIncomingRealDensity
  have hq : ContDiff ℝ 1 (fun e => (e-hardShiftBaseEnergy k i)/hardShiftJitterSlope c k) := by
    fun_prop
  exact (((hardShiftJitter_smooth 1).comp hq).div_const _).mul contDiff_const

/-- First-shift integration by parts on the exact incoming-energy interval.
The smooth factor contains the packet and spin coefficient. The endpoints
vanish by the canonical jitter, and either frequency sign is allowed. -/
theorem hardShiftIncomingRealDensity_ibp (c : Constants) (k : Shell 3)
    (i : Fin 2) (n₀ : Angle) (hs : 0 < hardShiftJitterSlope c k)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {ω : ℝ} (hω : ω ≠ 0) :
    let a := hardShiftBaseEnergy k i - hardShiftJitterSlope c k/2
    let b := hardShiftBaseEnergy k i + hardShiftJitterSlope c k/2
    let F := fun e => (hardShiftIncomingRealDensity c k i n₀ e : ℂ) * f e
    ‖∫ e in a..b, cis (ω*(energy k-e)) * F e‖ ≤
      (∫ e in a..b, ‖deriv F e‖)/|ω| := by
  let β := hardShiftBaseEnergy k i
  let σ := hardShiftJitterSlope c k
  let a := β-σ/2
  let b := β+σ/2
  let F := fun e => (hardShiftIncomingRealDensity c k i n₀ e : ℂ) * f e
  let P := fun e => cis (ω*(energy k-e))
  let C := Complex.I * ((-ω : ℝ) : ℂ)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hF : ContDiff ℝ 1 F :=
    (Complex.ofRealCLM.contDiff.comp (hardShiftIncomingRealDensity_smooth c k i n₀)).mul hf
  have hP (e : ℝ) : HasDerivAt P (P e*C) e :=
    hasDerivAt_cis_radial (((hasDerivAt_id e).const_sub (energy k)).const_mul ω |>.congr_deriv
      (by simp))
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun e => (hP e).continuousAt
  have ha : F a = 0 := by
    have hqa : (a-β)/σ = -(1/2 : ℝ) := by
      dsimp [a]
      field_simp [show σ ≠ 0 from hs.ne']
      ring
    have hj : jitter ((a-β)/σ) = 0 := by
      apply hardShift_jitter_eq_zero
      rw [hqa]
      norm_num
    have hzero : hardShiftIncomingRealDensity c k i n₀ a = 0 := by
      change jitter ((a-β)/σ)/σ * _ = 0
      rw [hj, zero_div, zero_mul]
    simp [F, hzero]
  have hb : F b = 0 := by
    have hqb : (b-β)/σ = (1/2 : ℝ) := by
      dsimp [b]
      field_simp [show σ ≠ 0 from hs.ne']
      ring
    have hj : jitter ((b-β)/σ) = 0 := by
      apply hardShift_jitter_eq_zero
      rw [hqb]
      norm_num
    have hzero : hardShiftIncomingRealDensity c k i n₀ b = 0 := by
      change jitter ((b-β)/σ)/σ * _ = 0
      rw [hj, zero_div, zero_mul]
    simp [F, hzero]
  have hD := hF.continuous_deriv_one
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hF.continuous.continuousOn hPc.continuousOn
    (fun e _ => (hF.differentiable (by norm_num) e).hasDerivAt) (fun e _ => hP e)
    (hD.intervalIntegrable a b) ((hPc.mul continuous_const).intervalIntegrable a b)
  have hmul : (fun e => F e*(P e*C)) = fun e => C*(P e*F e) := by
    funext e
    ring
  rw [ha, hb, zero_mul, zero_mul, sub_self, zero_sub] at h
  change (∫ e in a..b, F e*(P e*C)) = _ at h
  rw [hmul, intervalIntegral.integral_const_mul] at h
  have hC : ‖C‖ = |ω| := by
    simp [C, Complex.norm_real, Real.norm_eq_abs]
  have hP₁ (e : ℝ) : ‖P e‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  change ‖∫ e in a..b, P e * F e‖ ≤ (∫ e in a..b, ‖deriv F e‖)/|ω|
  apply (le_div_iff₀ (abs_pos.mpr hω)).mpr
  rw [mul_comm, ← hC, ← norm_mul, h, norm_neg]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
  simp only [norm_mul, hP₁, mul_one]

end QG.Scalar.Scattering
