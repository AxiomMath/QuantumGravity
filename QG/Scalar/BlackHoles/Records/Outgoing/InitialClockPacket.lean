import QG.Scalar.BlackHoles.Records.Outgoing.PhysicalClockEmbedding
import QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval
import QG.Scalar.BlackHoles.Records.Outgoing.DialTails

/-! The prepared resonant dial is the normalized finite projection of the physical packet. -/

noncomputable section
open Filter Set Function MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition

variable {R : ℝ}

def initialClockProfile (ξ : Dial R) (q : ℝ) : ℂ :=
  clockEnvelope ξ (fun q => cis (central R * q)) q

private theorem initialClockProfile_smooth (ξ : Dial R) (k : ℕ) :
    ContDiff ℝ k (initialClockProfile ξ) := by
  unfold initialClockProfile clockEnvelope cis
  have ha : ContDiff ℝ k (fun q : ℝ => (central R) * q) := by fun_prop
  have hb₀ : ContDiff ℝ k (fun q : ℝ => (↑(central R * q) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ha
  have hb : ContDiff ℝ k (fun q : ℝ => Complex.I * ↑(central R * q)) :=
    contDiff_const.mul hb₀
  have hc : ContDiff ℝ k (fun q : ℝ => ξ.bump (q / width R) / Real.sqrt (width R)) :=
    ((ξ.shape.1 k).comp (by fun_prop)).div_const _
  exact ((Complex.contDiff_exp (𝕜 := ℝ)).comp hb).mul
    (Complex.ofRealCLM.contDiff.comp hc)

private theorem initialClockProfile_support (ξ : Dial R) (hR : 0 < R) :
    tsupport (initialClockProfile ξ) ⊆ Ioo (-width R) (width R) := by
  have hw : 0 < width R := Real.rpow_pos_of_pos hR _
  have hc : IsClosed {q : ℝ | q / width R ∈ tsupport ξ.bump} :=
    (isClosed_tsupport _).preimage (continuous_id.div_const _)
  have hs : support (initialClockProfile ξ) ⊆ {q : ℝ | q / width R ∈ tsupport ξ.bump} := by
    intro q hq
    apply subset_tsupport
    intro he
    apply hq
    rw [initialClockProfile, clockEnvelope, he, zero_div, Complex.ofReal_zero, mul_zero]
  intro q hq
  have h := ξ.shape.2.2.2 (closure_minimal hs hc hq)
  exact ⟨by linarith [(lt_div_iff₀ hw).mp h.1], by simpa using (div_lt_iff₀ hw).mp h.2⟩

private theorem initialClockProfile_memLp (ξ : Dial R) (hR : 0 < R) :
    MemLp (initialClockProfile ξ) 2 volume :=
  (initialClockProfile_smooth ξ 0).continuous.memLp_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      ((initialClockProfile_support ξ hR).trans Ioo_subset_Icc_self))

/-- Unprojected compact packet at the initial clock origin. -/
def initialClockPacket (ξ : Dial R) (hR : 0 < R) : (ClockL2 (.mk ℂ)).E :=
  (initialClockProfile_memLp ξ hR).toLp _

theorem initialClockPacket_ae (ξ : Dial R) (hR : 0 < R) :
    (initialClockPacket ξ hR : ℝ → ℂ) =ᵐ[volume] initialClockProfile ξ :=
  (initialClockProfile_memLp ξ hR).coeFn_toLp

theorem initialClockPacket_norm (ξ : Dial R) (hR : 0 < R) :
    ‖initialClockPacket ξ hR‖ = 1 := by
  have hw : 0 < width R := Real.rpow_pos_of_pos hR _
  have hsq (q : ℝ) : ‖initialClockProfile ξ q‖ ^ 2 =
      (ξ.bump (q / width R)) ^ 2 / width R := by
    rw [initialClockProfile, clockEnvelope, norm_mul, cis, Complex.norm_exp_I_mul_ofReal,
      one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hw.le]
  have hi : (∫ q : ℝ, ‖initialClockProfile ξ q‖ ^ 2) = 1 := by
    simp_rw [hsq]
    rw [integral_div, Measure.integral_comp_div (fun q => ξ.bump q ^ 2),
      abs_of_pos hw, ξ.shape.2.2.1, smul_eq_mul, mul_one, div_self hw.ne']
  have he : ‖initialClockPacket ξ hR‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
    have hh : (∫ q : ℝ, ⟪initialClockPacket ξ hR q, initialClockPacket ξ hR q⟫_ℂ) =
        ∫ q : ℝ, ((‖initialClockProfile ξ q‖ ^ 2 : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [initialClockPacket_ae ξ hR] with q hq
      rw [hq]
      simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (initialClockProfile ξ q))
    rw [hh, integral_complex_ofReal, hi]
    rfl
  nlinarith [norm_nonneg (initialClockPacket ξ hR)]

private theorem initialClockPhase_diff (a b q : ℝ) :
    conj (cis (a * q)) * cis (b * q) = cis ((b - a) * q) := by
  rw [cis, cis, cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- The physical Fourier bra recovers the exact coefficient in the dial contract. -/
theorem initialClockPacket_coeff (ξ : Dial R) (hR : 0 < R) (j : Fin (dimension R ξ.T)) :
    ⟪dialFourierIso ξ 0 0 (ket j), initialClockPacket ξ hR⟫_ℂ =
      dialFourierCoefficient ξ.bump R ξ.T j.val := by
  rw [dialFourierIso_ket, L2.inner_def]
  have hpoint (q : ℝ) : ⟪dialFourierMode ξ 0 0 j q, initialClockProfile ξ q⟫_ℂ =
      (Ioc (-ξ.T / 2) (ξ.T / 2)).indicator
        (fun q => ((ξ.bump (q / width R) : ℝ) : ℂ) *
          cis ((central R - modePrice ξ.T j.val) * q) / Real.sqrt (width R * ξ.T)) q := by
    have hb : 0 - ξ.T / 2 = -ξ.T / 2 := by ring
    unfold dialFourierMode
    rw [hb, zero_add]
    by_cases hq : q ∈ Ioc (-ξ.T / 2) (ξ.T / 2)
    · simp only [indicator_of_mem hq, add_zero, initialClockProfile, clockEnvelope,
        RCLike.inner_apply', map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_div]
      have hroot : Real.sqrt (width R * ξ.T) = Real.sqrt (width R) * Real.sqrt ξ.T :=
        Real.sqrt_mul (Real.rpow_nonneg hR.le _) _
      rw [hroot, Complex.ofReal_mul]
      simp only [div_eq_mul_inv, mul_inv]
      calc
        _ = ((ξ.bump (q / width R) : ℝ) : ℂ) *
            (conj (cis (modePrice ξ.T j.val * q)) * cis (central R * q)) *
            ((Real.sqrt (width R) : ℂ)⁻¹ * (Real.sqrt ξ.T : ℂ)⁻¹) := by ring
        _ = _ := by
          rw [initialClockPhase_diff]
          simp only [div_eq_mul_inv]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, inner_zero_left]
  have hi : (∫ q : ℝ, ⟪dialFourierModeL2 ξ 0 0 j q, initialClockPacket ξ hR q⟫_ℂ) =
      ∫ q : ℝ, (Ioc (-ξ.T / 2) (ξ.T / 2)).indicator
        (fun q => ((ξ.bump (q / width R) : ℝ) : ℂ) *
          cis ((central R - modePrice ξ.T j.val) * q) / Real.sqrt (width R * ξ.T)) q := by
    apply integral_congr_ae
    filter_upwards [dialFourierModeL2_ae ξ 0 0 j, initialClockPacket_ae ξ hR] with q hj hq
    rw [hj, hq, hpoint]
  rw [hi, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith [ξ.pos]),
    intervalIntegral.integral_div, dialFourierCoefficient]

/-- The normalized prepared state is exactly the adjoint projection of the
unprojected packet divided by the positive norm of the retained component. -/
theorem initialClockPacket_projection (ξ : Dial R) (hR : 0 < R) :
    let U := dialFourierIso ξ 0 0
    let y := U.toContinuousLinearMap.adjoint (initialClockPacket ξ hR)
    0 < ‖y‖ ∧ ξ.state = ((‖y‖⁻¹ : ℝ) : ℂ) • y := by
  dsimp only
  let U := dialFourierIso ξ 0 0
  let y := U.toContinuousLinearMap.adjoint (initialClockPacket ξ hR)
  obtain ⟨hunit, k, hk, hcoeff⟩ := ξ.initial
  have hstate : ξ.state = (k : ℂ) • y := by
    let b := EuclideanSpace.basisFun (Fin (dimension R ξ.T)) ℂ
    apply b.repr.injective
    apply PiLp.ext
    intro j
    change b.repr ξ.state j = b.repr ((k : ℂ) • y) j
    rw [b.repr_apply_apply, b.repr_apply_apply]
    change ⟪ket j, ξ.state⟫_ℂ = ⟪ket j, (k : ℂ) • y⟫_ℂ
    rw [inner_smul_right, hcoeff]
    change (k : ℂ) * _ / _ = (k : ℂ) * ⟪ket j, U.toContinuousLinearMap.adjoint _⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    change (k : ℂ) * _ / _ = (k : ℂ) * ⟪U (ket j), initialClockPacket ξ hR⟫_ℂ
    rw [initialClockPacket_coeff, dialFourierCoefficient, mul_div_assoc]
  have hn : k * ‖y‖ = 1 := by
    rw [hstate, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk] at hunit
    exact hunit
  have hy : 0 < ‖y‖ := by
    by_contra! hh
    have hz := mul_nonpos_of_nonneg_of_nonpos hk.le hh
    linarith
  have hi : k = ‖y‖⁻¹ := (eq_div_iff hy.ne').2 hn |>.trans (one_div _)
  exact ⟨hy, by rwa [hi] at hstate⟩

/-- The physical projection error squared is exactly the omitted mass. -/
theorem resonantInitialClock_omission (hR : 0 < R) (lower : ℝ) :
    let ξ := resonantDial R lower hR
    let U := dialFourierIso ξ 0 0
    ‖initialClockPacket ξ hR - projector U (initialClockPacket ξ hR)‖ ^ 2 =
      resonantDial_omittedMoment R hR lower 0 := by
  let ξ := resonantDial R lower hR
  let U := dialFourierIso ξ 0 0
  let f := initialClockPacket ξ hR
  let y := U.toContinuousLinearMap.adjoint f
  have hcoef (j : Fin (dimension R ξ.T)) : ⟪ket j, y⟫_ℂ =
      dialFourierCoefficient nonnegativeGuide R ξ.T j.val := by
    change ⟪ket j, U.toContinuousLinearMap.adjoint f⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact initialClockPacket_coeff ξ hR j
  have hpy : ‖y‖ ^ 2 = ∑ j : Fin (dimension R ξ.T),
      ‖dialFourierCoefficient nonnegativeGuide R ξ.T j.val‖ ^ 2 := by
    rw [← (EuclideanSpace.basisFun (Fin (dimension R ξ.T)) ℂ).sum_sq_norm_inner_right]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hcoef j)
  have horth : ⟪f, U y⟫_ℂ = (‖y‖ ^ 2 : ℝ) := by
    change ⟪f, U.toContinuousLinearMap y⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    change ⟪y, y⟫_ℂ = _
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y)
  change ‖f - U y‖ ^ 2 = _
  have hre : RCLike.re (K := ℂ) (↑(‖y‖ ^ 2) : ℂ) = ‖y‖ ^ 2 := rfl
  rw [norm_sub_sq (𝕜 := ℂ), horth, U.norm_map, hre, show ‖f‖ = 1 from initialClockPacket_norm ξ hR, hpy,
    resonantDial_omittedMass_eq hR lower]
  ring

/-- Squared retained norm in the adjoint projection and its deficit form. -/
theorem resonantInitialClock_normalization (hR : 0 < R) (lower : ℝ) :
    let ξ := resonantDial R lower hR
    let U := dialFourierIso ξ 0 0
    let y := U.toContinuousLinearMap.adjoint (initialClockPacket ξ hR)
    0 < ‖y‖ ∧ ‖y‖ ≤ 1 ∧
      1 - ‖y‖ ≤ resonantDial_omittedMoment R hR lower 0 ∧
      ξ.state - y = ((1 - ‖y‖ : ℝ) : ℂ) • ξ.state := by
  let ξ := resonantDial R lower hR
  let U := dialFourierIso ξ 0 0
  let f := initialClockPacket ξ hR
  let y := U.toContinuousLinearMap.adjoint f
  obtain ⟨hy, hs⟩ := initialClockPacket_projection ξ hR
  change 0 < ‖y‖ at hy
  change ξ.state = ((‖y‖⁻¹ : ℝ) : ℂ) • y at hs
  have hu : ‖U.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact U.norm_toContinuousLinearMap_le
  have hy₁ : ‖y‖ ≤ 1 := by
    have hh := U.toContinuousLinearMap.adjoint.le_of_opNorm_le hu f
    rw [one_mul, show ‖f‖ = 1 from initialClockPacket_norm ξ hR] at hh
    exact hh
  have horth : ⟪f, U y⟫_ℂ = (‖y‖ ^ 2 : ℝ) := by
    change ⟪f, U.toContinuousLinearMap y⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    change ⟪y, y⟫_ℂ = _
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y)
  have hmass := resonantInitialClock_omission hR lower
  change ‖f - U y‖ ^ 2 = _ at hmass
  have hre : RCLike.re (K := ℂ) (↑(‖y‖ ^ 2) : ℂ) = ‖y‖ ^ 2 := rfl
  rw [norm_sub_sq (𝕜 := ℂ), horth, U.norm_map, hre, show ‖f‖ = 1 from initialClockPacket_norm ξ hR] at hmass
  refine ⟨hy, hy₁, ?_, ?_⟩
  · nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hy₁)]
  · have hey : (‖y‖ : ℂ) • ξ.state = y := by
      rw [hs, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hy.ne',
        Complex.ofReal_one, one_smul]
    rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul, hey]

/-- Uniformly in the requested lower period, the normalized finite dial and
the initial compact comparison differ rapidly on the physical Bochner line. -/
theorem resonantInitialClock_error_rapid (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ (R : ℝ) (hR : 0 < R) (lower : ℝ),
      let ξ := resonantDial R lower hR
      ‖dialFourierIso ξ 0 0 ξ.state - initialClockPacket ξ hR‖ ≤ C * R ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, htail⟩ := resonantDial_omittedNorm_rapid 0 N
  refine ⟨2 * C, by positivity, fun R hR lower => ?_⟩
  let ξ := resonantDial R lower hR
  let U := dialFourierIso ξ 0 0
  let f := initialClockPacket ξ hR
  let y := U.toContinuousLinearMap.adjoint f
  have hm := resonantInitialClock_omission hR lower
  change ‖f - U y‖ ^ 2 = _ at hm
  have htail' : ‖U y - f‖ ≤ C * R ^ (-(N : ℝ)) := by
    have hh := htail R hR lower
    rw [← hm, Real.sqrt_sq (norm_nonneg _), norm_sub_rev f (U y)] at hh
    exact hh
  have hren : ‖U ξ.state - U y‖ ≤ ‖U y - f‖ := by
    rw [← map_sub, U.norm_map]
    calc
      _ = 1 - ‖y‖ := by
        have hh := (resonantInitialClock_normalization hR lower).2.2.2
        change ξ.state - y = ((1 - ‖y‖ : ℝ) : ℂ) • ξ.state at hh
        rw [hh, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (resonantInitialClock_normalization hR lower).2.1),
          ξ.initial.1, mul_one]
      _ = ‖f‖ - ‖U y‖ := by rw [U.norm_map, show ‖f‖ = 1 from initialClockPacket_norm ξ hR]
      _ ≤ _ := by rw [norm_sub_rev (U y) f]; exact norm_sub_norm_le _ _
  change ‖U ξ.state - f‖ ≤ _
  calc
    _ ≤ ‖U ξ.state - U y‖ + ‖U y - f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2 * C) * R ^ (-(N : ℝ)) := by linarith

private theorem initialClockPeriod_pos (ξ : Dial R) : -ξ.T / 2 < ξ.T / 2 := by
  linarith [ξ.pos]

private theorem clockIntervalCoeff_integral {T : ℝ} (hT : 0 < T) {a : ℝ}
    (f : ℝ → ℂ) (n : ℤ) (hab : a < a + T) :
    clockColumnCoeffOn hab f n =
      (∫ q in a..a + T, cis (-(dialCenteredFreq T n) * q) * f q) / Real.sqrt T := by
  have hlen : a + T - a = T := by ring
  have hphase (q : ℝ) : fourier (-n) (q : AddCircle (a + T - a)) =
      cis (-(dialCenteredFreq T n) * q) := by
    rw [fourier_coe_apply, cis, hlen]
    congr 1
    push_cast [dialCenteredFreq]
    ring
  unfold clockColumnCoeffOn
  rw [fourierCoeffOn_eq_integral]
  simp_rw [hphase, hlen, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul]
  have hsq := Real.sq_sqrt hT.le
  have hs : Real.sqrt T * (1 / T) = (Real.sqrt T)⁻¹ := by
    have hh : Real.sqrt T ≠ 0 := (Real.sqrt_pos.2 hT).ne'
    field_simp
    nlinarith
  rw [hs, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

private theorem clockCenteredCoeff_integral (ξ : Dial R) (f : ℝ → ℂ) (n : ℤ) :
    clockColumnCoeffOn (initialClockPeriod_pos ξ) f n =
      (∫ q in -ξ.T / 2..ξ.T / 2, cis (-(dialCenteredFreq ξ.T n) * q) * f q) / Real.sqrt ξ.T := by
  have h : -ξ.T / 2 + ξ.T = ξ.T / 2 := by ring
  simpa only [h] using clockIntervalCoeff_integral ξ.pos (a := -ξ.T / 2) f n
    (by linarith [ξ.pos])

private theorem initialClockProfile_centered_coeff (ξ : Dial R) (hR : 0 < R)
    {m : ℕ} (hm : modePrice ξ.T m = central R) (n : ℤ) :
    clockColumnCoeffOn (initialClockPeriod_pos ξ) (initialClockProfile ξ) (n + (m : ℤ)) =
      dialCenteredCoefficient ξ.bump (width R) ξ.T n := by
  have hfreq : dialCenteredFreq ξ.T (n + (m : ℤ)) = dialCenteredFreq ξ.T n + central R := by
    rw [← hm]
    unfold dialCenteredFreq modePrice
    push_cast
    ring
  have hpoint (q : ℝ) :
      cis (-(dialCenteredFreq ξ.T (n + (m : ℤ))) * q) * initialClockProfile ξ q =
      (((ξ.bump (q / width R) : ℝ) : ℂ) * cis (-(dialCenteredFreq ξ.T n) * q)) /
        Real.sqrt (width R) := by
    rw [initialClockProfile, clockEnvelope, Complex.ofReal_div]
    have hphase : cis (-(dialCenteredFreq ξ.T (n + (m : ℤ))) * q) * cis (central R * q) =
        cis (-(dialCenteredFreq ξ.T n) * q) := by
      rw [cis, cis, cis, ← Complex.exp_add, hfreq]
      congr 1
      push_cast
      ring
    rw [← mul_assoc, hphase]
    ring
  rw [clockCenteredCoeff_integral]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_div, dialCenteredCoefficient, div_div,
    Real.sqrt_mul (show 0 ≤ width R from Real.rpow_nonneg hR.le _) ξ.T, Complex.ofReal_mul]
  rfl

private def initialClockMomentumProfile (ξ : Dial R) (q : ℝ) : ℂ :=
  -Complex.I * deriv (initialClockProfile ξ) q

private theorem initialClockMomentumProfile_continuous (ξ : Dial R) :
    Continuous (initialClockMomentumProfile ξ) := by
  exact continuous_const.mul ((initialClockProfile_smooth ξ 1).continuous_deriv (by norm_num))

private theorem initialClockMomentumProfile_support (ξ : Dial R) (hR : 0 < R) :
    tsupport (initialClockMomentumProfile ξ) ⊆ Ioo (-width R) (width R) := by
  have hs : support (initialClockMomentumProfile ξ) ⊆ support (deriv (initialClockProfile ξ)) := by
    intro q hq he
    apply hq
    rw [initialClockMomentumProfile, he, mul_zero]
  exact (closure_mono hs).trans (tsupport_deriv_subset.trans (initialClockProfile_support ξ hR))

private theorem initialClockMomentumProfile_memLp (ξ : Dial R) (hR : 0 < R) :
    MemLp (initialClockMomentumProfile ξ) 2 volume :=
  (initialClockMomentumProfile_continuous ξ).memLp_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      ((initialClockMomentumProfile_support ξ hR).trans Ioo_subset_Icc_self))

/-- The physical clock derivative of the smooth initial packet on its period. -/
def initialClockMomentum (ξ : Dial R) (hR : 0 < R) : (ClockL2 (.mk ℂ)).E :=
  (initialClockMomentumProfile_memLp ξ hR).toLp _

private theorem initialClockMomentum_ae (ξ : Dial R) (hR : 0 < R) :
    (initialClockMomentum ξ hR : ℝ → ℂ) =ᵐ[volume] initialClockMomentumProfile ξ :=
  (initialClockMomentumProfile_memLp ξ hR).coeFn_toLp

private theorem initialClockMomentum_coeff (ξ : Dial R) (hR : 0 < R)
    (hwidth : 2 * width R < ξ.T) (n : ℤ) :
    clockColumnCoeffOn (initialClockPeriod_pos ξ) (initialClockMomentumProfile ξ) n =
      (dialCenteredFreq ξ.T n : ℂ) * clockColumnCoeffOn (initialClockPeriod_pos ξ)
        (initialClockProfile ξ) n := by
  have ha : initialClockProfile ξ (-ξ.T / 2) = 0 := by
    apply notMem_support.mp
    intro h
    have hh := initialClockProfile_support ξ hR (subset_tsupport _ h)
    linarith [hh.1]
  have hb : initialClockProfile ξ (ξ.T / 2) = 0 := by
    apply notMem_support.mp
    intro h
    have hh := initialClockProfile_support ξ hR (subset_tsupport _ h)
    linarith [hh.2]
  have hder := clockColumnCoeffOn_deriv (initialClockPeriod_pos ξ)
    (fun q => ((initialClockProfile_smooth ξ 1).differentiable (by norm_num) q).hasDerivAt)
    ((initialClockProfile_smooth ξ 1).continuous_deriv (by norm_num)) ha hb n
  have hmul : clockColumnCoeffOn (initialClockPeriod_pos ξ) (initialClockMomentumProfile ξ) n =
      (-Complex.I) * clockColumnCoeffOn (initialClockPeriod_pos ξ) (deriv (initialClockProfile ξ)) n := by
    unfold initialClockMomentumProfile clockColumnCoeffOn
    rw [fourierCoeffOn.const_mul]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    ring
  rw [hmul]
  change (-Complex.I) * clockColumnCoeffOn (initialClockPeriod_pos ξ)
    (deriv (initialClockProfile ξ)) n = _
  rw [hder, show ξ.T / 2 - (-ξ.T / 2) = ξ.T by ring, smul_eq_mul]
  rw [show -Complex.I * ((dialCenteredFreq ξ.T n : ℂ) * Complex.I *
    clockColumnCoeffOn (initialClockPeriod_pos ξ) (initialClockProfile ξ) n) =
      (dialCenteredFreq ξ.T n : ℂ) * (-(Complex.I * Complex.I)) *
        clockColumnCoeffOn (initialClockPeriod_pos ξ) (initialClockProfile ξ) n by ring,
    Complex.I_mul_I, neg_neg, mul_one]

private theorem clockFinitePeriod_bra (ξ : Dial R) (j : Fin (dimension R ξ.T))
    (f : ℝ → ℂ) (hf : MemLp f 2 volume) :
    ⟪dialFourierIso ξ 0 0 (ket j), hf.toLp f⟫_ℂ =
      clockColumnCoeffOn (initialClockPeriod_pos ξ) f (j.val : ℤ) := by
  rw [clockCenteredCoeff_integral, dialFourierIso_ket, L2.inner_def]
  have hprice : dialCenteredFreq ξ.T (j.val : ℤ) = modePrice ξ.T j.val := by
    unfold dialCenteredFreq modePrice
    norm_cast
  have hphase (q : ℝ) : conj (cis (modePrice ξ.T j.val * q)) =
      cis (-modePrice ξ.T j.val * q) := by
    simpa only [zero_mul, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, zero_sub] using initialClockPhase_diff (modePrice ξ.T j.val) 0 q
  let K (q : ℝ) : ℂ := (Real.sqrt ξ.T : ℂ)⁻¹ *
    (cis (-modePrice ξ.T j.val * q) * f q)
  have he : (∫ q : ℝ, ⟪dialFourierModeL2 ξ 0 0 j q, (hf.toLp f) q⟫_ℂ) =
      ∫ q : ℝ, (Ioc (-ξ.T / 2) (ξ.T / 2)).indicator K q := by
    apply integral_congr_ae
    filter_upwards [dialFourierModeL2_ae ξ 0 0 j, hf.coeFn_toLp] with q h₁ h₂
    rw [h₁, h₂, dialFourierMode, show 0 - ξ.T / 2 = -ξ.T / 2 by ring, zero_add]
    by_cases hq : q ∈ Ioc (-ξ.T / 2) (ξ.T / 2)
    · simp only [indicator_of_mem hq, add_zero, RCLike.inner_apply', map_mul, map_inv₀,
        Complex.conj_ofReal, hphase, K, mul_assoc]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, inner_zero_left]
  rw [he, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (initialClockPeriod_pos ξ).le, hprice]
  unfold K
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem clockTick_coordinate (ξ : Dial R) (v : ξ.H.E) (j : Fin (dimension R ξ.T)) :
    ⟪ket j, tick ξ v⟫_ℂ = (modePrice ξ.T j.val : ℂ) * ⟪ket j, v⟫_ℂ := by
  have hh (k : Fin (dimension R ξ.T)) : ⟪ket j, ket k⟫_ℂ = if j = k then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun _ ℂ).orthonormal j k
  simp only [tick, sum_apply, inner_sum, ← Complex.coe_smul, smul_apply, inner_smul_right,
    diag, mu, ScalarModel.outer, InnerProductSpace.rankOne_apply, hh]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · simp

/-- The finite compression of the physical derivative is the installed tick,
with the same normalization as the state projection. -/
theorem initialClockMomentum_projection (ξ : Dial R) (hR : 0 < R)
    (hwidth : 2 * width R < ξ.T) :
    let U := dialFourierIso ξ 0 0
    U.toContinuousLinearMap.adjoint (initialClockMomentum ξ hR) =
      tick ξ (U.toContinuousLinearMap.adjoint (initialClockPacket ξ hR)) := by
  let U := dialFourierIso ξ 0 0
  let b := EuclideanSpace.basisFun (Fin (dimension R ξ.T)) ℂ
  dsimp only
  apply b.repr.injective
  apply PiLp.ext
  intro j
  change b.repr _ j = b.repr _ j
  rw [b.repr_apply_apply, b.repr_apply_apply]
  change ⟪ket j, U.toContinuousLinearMap.adjoint (initialClockMomentum ξ hR)⟫_ℂ =
    ⟪ket j, tick ξ (U.toContinuousLinearMap.adjoint (initialClockPacket ξ hR))⟫_ℂ
  rw [clockTick_coordinate, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪U (ket j), (initialClockMomentumProfile_memLp ξ hR).toLp _⟫_ℂ =
    (modePrice ξ.T j.val : ℂ) * ⟪U (ket j), (initialClockProfile_memLp ξ hR).toLp _⟫_ℂ
  rw [clockFinitePeriod_bra, clockFinitePeriod_bra, initialClockMomentum_coeff ξ hR hwidth]
  congr 2

private theorem clockMomentum_hasSum_centered (ξ : Dial R) (hR : 0 < R)
    (hwidth : 2 * width R < ξ.T) {m : ℕ} (hm : modePrice ξ.T m = central R) :
    HasSum (fun n : ℤ => (central R + dialCenteredFreq ξ.T n) ^ 2 *
      ‖dialCenteredCoefficient ξ.bump (width R) ξ.T n‖ ^ 2) (‖initialClockMomentum ξ hR‖ ^ 2) := by
  have hnorm : ‖initialClockMomentum ξ hR‖ ^ 2 =
      ∫ q in -ξ.T / 2..ξ.T / 2, ‖initialClockMomentumProfile ξ q‖ ^ 2 := by
    have he : (∫ q : ℝ, ⟪initialClockMomentum ξ hR q, initialClockMomentum ξ hR q⟫_ℂ) =
        ∫ q : ℝ, ((‖initialClockMomentumProfile ξ q‖ ^ 2 : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [initialClockMomentum_ae ξ hR] with q hq
      rw [hq]
      simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (initialClockMomentumProfile ξ q))
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, he, integral_complex_ofReal]
    change (∫ q : ℝ, ‖initialClockMomentumProfile ξ q‖ ^ 2) = _
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro q hq
    have hh : q ∈ support (initialClockMomentumProfile ξ) := by
      intro hz
      apply hq
      simp [hz]
    have hh' := initialClockMomentumProfile_support ξ hR (subset_tsupport _ hh)
    exact ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
  have hs := hasSum_sq_clockColumnCoeffOn (initialClockPeriod_pos ξ)
    ((initialClockMomentumProfile_memLp ξ hR).restrict (Ioc (-ξ.T / 2) (ξ.T / 2)))
  rw [← hnorm] at hs
  have hs' := (Equiv.addRight (m : ℤ)).hasSum_iff.mpr hs
  refine hs'.congr_fun fun n => ?_
  symm
  change ‖clockColumnCoeffOn (initialClockPeriod_pos ξ) (initialClockMomentumProfile ξ)
    (n + (m : ℤ))‖ ^ 2 = _
  have hfreq : dialCenteredFreq ξ.T (n + (m : ℤ)) = central R + dialCenteredFreq ξ.T n := by
    rw [← hm]
    unfold modePrice dialCenteredFreq
    push_cast
    ring
  rw [initialClockMomentum_coeff ξ hR hwidth, initialClockProfile_centered_coeff ξ hR hm,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hfreq]

private theorem resonantInitialClock_momentum_omission (hR : 0 < R) (lower : ℝ) :
    let ξ := resonantDial R lower hR
    let U := dialFourierIso ξ 0 0
    ‖initialClockMomentum ξ hR - projector U (initialClockMomentum ξ hR)‖ ^ 2 ≤
      resonantDial_omittedGraphSq R hR lower := by
  let ξ := resonantDial R lower hR
  let m := resonantDialMode R lower
  let T := ξ.T
  let e : Fin (dimension R T) ↪ ℤ :=
    ⟨fun j => (j.val : ℤ) - m, fun {j k} he => Fin.ext (by
      change (j.val : ℤ) - (m : ℤ) = (k.val : ℤ) - (m : ℤ) at he
      omega)⟩
  let s := Finset.univ.map e
  let U := dialFourierIso ξ 0 0
  let f := initialClockMomentum ξ hR
  let z := U.toContinuousLinearMap.adjoint f
  let A (n : ℤ) := ‖dialCenteredCoefficient nonnegativeGuide (width R) T n‖ ^ 2
  let p (n : ℤ) := central R + dialCenteredFreq T n
  let G (n : ℤ) := p n ^ 2 * A n
  have hm : 0 < m := by unfold m resonantDialMode; omega
  have hwidth : 2 * width R < T := (le_max_right lower _).trans_lt
    (resonantDialPeriod_bounds hR lower).1
  have hres : modePrice T m = central R := resonantDialPeriod_middle_price hR hm
  have hG : HasSum G (‖f‖ ^ 2) := clockMomentum_hasSum_centered ξ hR hwidth hres
  have hA : Summable A :=
    (dialCentered_parseval (Real.rpow_pos_of_pos hR _) hwidth).1.summable
  have hband : (s : Set ℤ) = Icc (-(m : ℤ)) m := by
    rw [← resonantDial_centered_index_range hR m]
    ext n
    change n ∈ Finset.univ.map e ↔ ∃ j : Fin (dimension R T), (j.val : ℤ) - m = n
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    rfl
  have hcoef (j : Fin (dimension R T)) : ‖⟪ket j, z⟫_ℂ‖ ^ 2 = G (e j) := by
    change ‖⟪ket j, U.toContinuousLinearMap.adjoint (initialClockMomentum ξ hR)⟫_ℂ‖ ^ 2 = _
    rw [initialClockMomentum_projection ξ hR hwidth, clockTick_coordinate,
      ContinuousLinearMap.adjoint_inner_right]
    change ‖(modePrice T j.val : ℂ) * ⟪U (ket j), initialClockPacket ξ hR⟫_ℂ‖ ^ 2 = _
    rw [initialClockPacket_coeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hfreq := resonantDial_centered_modePrice hR hm j.val
    change modePrice T j.val - central R = dialCenteredFreq T (e j) at hfreq
    have hp : modePrice T j.val = p (e j) := by unfold p; linarith
    rw [hp]
    change p (e j) ^ 2 *
      ‖dialFourierCoefficient nonnegativeGuide R (resonantDialPeriod R m) j.val‖ ^ 2 = _
    rw [resonantDial_fourier_coefficient hR hm]
    rfl
  have hretained : (∑ n ∈ s, G n) = ‖z‖ ^ 2 := by
    rw [show s = Finset.univ.map e from rfl, Finset.sum_map,
      ← (EuclideanSpace.basisFun (Fin (dimension R T)) ℂ).sum_sq_norm_inner_right]
    exact Finset.sum_congr rfl fun j _ => (hcoef j).symm
  let O := dialOmittedModes m
  have hsplit := hG.summable.sum_add_tsum_compl (s := s)
  rw [hG.tsum_eq, hretained, hband] at hsplit
  change ‖z‖ ^ 2 + (∑' n : O, G n) = ‖f‖ ^ 2 at hsplit
  have horth : ⟪f, U z⟫_ℂ = (‖z‖ ^ 2 : ℝ) := by
    change ⟪f, U.toContinuousLinearMap z⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    change ⟪z, z⟫_ℂ = _
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z)
  have hre : RCLike.re (K := ℂ) (↑(‖z‖ ^ 2) : ℂ) = ‖z‖ ^ 2 := rfl
  have he : ‖f - U z‖ ^ 2 = ∑' n : O, G n := by
    rw [norm_sub_sq (𝕜 := ℂ), horth, U.norm_map, hre]
    linarith
  change ‖f - U z‖ ^ 2 ≤ _
  rw [he]
  have ha : Summable (fun n : O => A n) := hA.comp_injective Subtype.val_injective
  have hg : Summable (fun n : O => G n) := hG.summable.comp_injective Subtype.val_injective
  have hsum : Summable fun n : O => (1 + p n ^ 2) * A n :=
    (ha.add hg).congr fun n => by change A n + p n ^ 2 * A n = _; ring
  exact hg.tsum_le_tsum (fun n => by
    change p n ^ 2 * A n ≤ (1 + p n ^ 2) * A n
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)) hsum

/-- The prepared dial's positive frequency cutoff bounds the number
reading on the whole dial Hilbert space. -/
theorem resonantDial_tick_opNorm_le (hR : 0 < R) (lower : ℝ) :
    ‖tick (resonantDial R lower hR)‖ ≤ 2 * central R := by
  let ξ := resonantDial R lower hR
  let m := resonantDialMode R lower
  have hm : 0 < m := by unfold m resonantDialMode; omega
  have hc : 0 ≤ central R := Real.rpow_nonneg hR.le _
  have hres : modePrice ξ.T m = central R := resonantDialPeriod_middle_price hR hm
  have hprice (j : Fin (dimension R ξ.T)) : 0 ≤ modePrice ξ.T j.val ∧
      modePrice ξ.T j.val ≤ 2 * central R := by
    have hj : j.val ≤ 2 * m := by
      have h := j.isLt
      have hd : dimension R ξ.T = 2 * m + 1 := resonantDial_dimension hR lower
      omega
    have hscale : 0 ≤ 2 * Real.pi / ξ.T := by positivity [ξ.pos]
    rw [← hres]
    change 0 ≤ (2 * Real.pi * j.val) / ξ.T ∧
      (2 * Real.pi * j.val) / ξ.T ≤ 2 * ((2 * Real.pi * m) / ξ.T)
    rw [mul_div_right_comm (2 * Real.pi), mul_div_right_comm (2 * Real.pi)]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (2 * Real.pi / ξ.T) * ((2 * m : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hscale
      _ = _ := by push_cast; ring
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖tick ξ v‖ ≤ 2 * central R * ‖v‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  let b := EuclideanSpace.basisFun (Fin (dimension R ξ.T)) ℂ
  rw [← b.sum_sq_norm_inner_right]
  calc
    _ ≤ ∑ j : Fin (dimension R ξ.T), (2 * central R) ^ 2 * ‖⟪ket j, v⟫_ℂ‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      change ‖⟪ket j, tick ξ v⟫_ℂ‖ ^ 2 ≤ _
      rw [clockTick_coordinate, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (hprice j).1 (by positivity)).mpr (hprice j).2)
        (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum]
      change (2 * central R) ^ 2 * (∑ j, ‖⟪b j, v⟫_ℂ‖ ^ 2) = _
      rw [b.sum_sq_norm_inner_right]
      simp only [mul_pow]

private theorem resonantInitialClock_tick_le (hR : 0 < R) (lower : ℝ) :
    let ξ := resonantDial R lower hR
    ‖tick ξ ξ.state‖ ≤ 2 * central R := by
  let ξ := resonantDial R lower hR
  simpa only [ξ.initial.1, mul_one] using
    (tick ξ).le_of_opNorm_le (resonantDial_tick_opNorm_le hR lower) ξ.state

/-- The prepared normalized finite state and the smooth initial packet differ
rapidly also after applying the physical clock generator. -/
theorem resonantInitialClock_momentum_error_rapid (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ (R : ℝ) (hR : 1 ≤ R) (lower : ℝ),
      let hp : 0 < R := zero_lt_one.trans_le hR
      let ξ := resonantDial R lower hp
      ‖dialFourierIso ξ 0 0 (tick ξ ξ.state) - initialClockMomentum ξ hp‖ ≤
        C * R ^ (-(N : ℝ)) := by
  obtain ⟨A, hA, hgraph⟩ := resonantDial_omittedGraph_rapid N
  obtain ⟨B, hB, hmass⟩ := resonantDial_omittedNorm_rapid 0 (N + 1)
  refine ⟨A + 2 * B, by positivity, fun R hR lower => ?_⟩
  let hp : 0 < R := zero_lt_one.trans_le hR
  let ξ := resonantDial R lower hp
  let U := dialFourierIso ξ 0 0
  let y := U.toContinuousLinearMap.adjoint (initialClockPacket ξ hp)
  let f := initialClockMomentum ξ hp
  have hwidth : 2 * width R < ξ.T := (le_max_right lower _).trans_lt
    (resonantDialPeriod_bounds hp lower).1
  have hstep := resonantInitialClock_momentum_omission hp lower
  change ‖f - U (U.toContinuousLinearMap.adjoint f)‖ ^ 2 ≤ _ at hstep
  have hproj := initialClockMomentum_projection ξ hp hwidth
  change U.toContinuousLinearMap.adjoint f = tick ξ y at hproj
  rw [hproj, norm_sub_rev f] at hstep
  have hg : ‖U (tick ξ y) - f‖ ≤ A * R ^ (-(N : ℝ)) :=
    ((Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hstep)).mpr hstep).trans
      (hgraph R hp lower)
  have hn := resonantInitialClock_normalization hp lower
  change 0 < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ 1 - ‖y‖ ≤ _ ∧ ξ.state - y = _ at hn
  have hmassunit : 1 - ‖y‖ ≤ Real.sqrt (resonantDial_omittedMoment R hp lower 0) := by
    have ho := resonantInitialClock_omission hp lower
    change ‖initialClockPacket ξ hp - U y‖ ^ 2 = _ at ho
    rw [← ho, Real.sqrt_sq (norm_nonneg _), ← initialClockPacket_norm ξ hp, ← U.norm_map y]
    exact norm_sub_norm_le _ _
  have hpow : R * R ^ (-((N + 1 : ℕ) : ℝ)) = R ^ (-(N : ℝ)) := by
    calc
      _ = R ^ (1 : ℝ) * R ^ (-((N + 1 : ℕ) : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hp]; congr 1; push_cast; ring
  have hc : central R ≤ R := by
    unfold central
    nth_rw 2 [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hren : ‖U (tick ξ ξ.state) - U (tick ξ y)‖ ≤ (2 * B) * R ^ (-(N : ℝ)) := by
    rw [← map_sub, U.norm_map, ← map_sub, hn.2.2.2, map_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hn.2.1)]
    calc
      _ ≤ (B * R ^ (-((N + 1 : ℕ) : ℝ))) * (2 * R) :=
        mul_le_mul ((hmassunit).trans (hmass R hp lower))
          ((resonantInitialClock_tick_le hp lower).trans (by linarith))
          (norm_nonneg _) (by positivity)
      _ = (2 * B) * R ^ (-(N : ℝ)) := by rw [← hpow]; ring
  change ‖U (tick ξ ξ.state) - f‖ ≤ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U (tick ξ y)) _).trans
    ((add_le_add hren hg).trans_eq (by ring))

end QG.Scalar.Records
