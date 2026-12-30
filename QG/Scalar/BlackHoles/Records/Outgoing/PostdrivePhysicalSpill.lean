import QG.Scalar.BlackHoles.Records.Outgoing.PostdriveClockTransport

/-! Fourier coefficients of the physical spill on the installed resonant dial. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

open private initialClockPhase_diff from QG.Scalar.BlackHoles.Records.Outgoing.InitialClockPacket
open private clockColumnCoefficient_eq_coeffOn from QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

private theorem clockColumnCoeffOn_cis {K : Hilbert} {a b : ℝ} (hab : a < b)
    (f : ℝ → K.E) (n : ℤ) :
    clockColumnCoeffOn hab f n =
      ((Real.sqrt (b - a))⁻¹ : ℝ) •
        (∫ q in a..b, cis (-dialCenteredFreq (b - a) n * q) • f q) := by
  have hlen := sub_pos.mpr hab
  have hphase (q : ℝ) : fourier (-n) (q : AddCircle (b - a)) =
      cis (-dialCenteredFreq (b - a) n * q) := by
    rw [fourier_coe_apply, cis]
    congr 1
    push_cast [dialCenteredFreq]
    ring
  unfold clockColumnCoeffOn
  rw [fourierCoeffOn_eq_integral]
  simp_rw [hphase, smul_smul]
  have hs : Real.sqrt (b - a) * (1 / (b - a)) = (Real.sqrt (b - a))⁻¹ := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hlen), hlen.ne']
    nlinarith [Real.sq_sqrt hlen.le]
  rw [hs]

private theorem physicalClock_cis_continuous : Continuous cis := by
  unfold cis
  fun_prop

private theorem physicalClock_cis_norm (q : ℝ) : ‖cis q‖ = 1 := by
  rw [cis, Complex.norm_exp_I_mul_ofReal]

private theorem clockBandAdjoint_slice (Y : Engine E) (U : Iso Y.H (ClockL2 E.kit.H))
    (hF : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
        fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    (φ : (ClockL2 E.kit.H).E) (f : ℝ → E.kit.H.E) (hf : (φ : ℝ → E.kit.H.E) =ᵐ[volume] f)
    (j : Fin (dimension R Y.dial.T)) :
    schmidtSlice (swapLegs Y.parts) (U.toContinuousLinearMap.adjoint φ) (ket j) =
      (Real.sqrt Y.dial.T)⁻¹ •
        (∫ q in 0..Y.dial.T, cis (-modePrice Y.dial.T j.val * q) • f q) := by
  let T := Y.dial.T
  let a : ℂ := (Real.sqrt T : ℂ)⁻¹
  let g (q : ℝ) := cis (-modePrice T j.val * q) • f q
  have hm : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Y.dial.pos.le]
    have hφ : MemLp (φ : ℝ → E.kit.H.E) 2 volume := Lp.memLp φ
    have hf' : MemLp f 2 (volume.restrict (Ioc 0 T)) := (hφ.ae_eq hf).restrict _
    apply (hf'.integrable (by norm_num)).bdd_smul 1
    · exact ((physicalClock_cis_continuous.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact ae_of_all _ fun q => (physicalClock_cis_norm _).le
  apply ext_inner_left ℂ
  intro w
  change ⟪w, (pairWith Y.parts (ket j)).adjoint (U.toContinuousLinearMap.adjoint φ)⟫_ℂ =
    ⟪w, (Real.sqrt T)⁻¹ • ∫ q in 0..T, g q⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  change ⟪U (Y.parts.pair w (ket j)), φ⟫_ℂ = _
  rw [L2.inner_def]
  have hphase (q : ℝ) : conj (cis (modePrice T j.val * q)) =
      cis (-modePrice T j.val * q) := by
    simpa only [zero_mul, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, zero_sub] using initialClockPhase_diff (modePrice T j.val) 0 q
  have he : (∫ q : ℝ, ⟪U (Y.parts.pair w (ket j)) q, φ q⟫_ℂ) =
      ∫ q : ℝ, (Ioc 0 T).indicator (fun q => a * ⟪w, g q⟫_ℂ) q := by
    apply integral_congr_ae
    have hmode := hF (ket j) w
    rw [dialFourierIso_ket] at hmode
    filter_upwards [hmode, dialFourierModeL2_ae Y.dial (T / 2) 0 j, hf] with q h₁ h₂ h₃
    rw [h₁, h₂, h₃, dialFourierMode, sub_self, add_halves]
    by_cases hq : q ∈ Ioc 0 T
    · simp only [indicator_of_mem hq, add_zero, inner_smul_left, inner_smul_right,
        map_mul, map_inv₀, Complex.conj_ofReal, g, a, mul_assoc]
      exact congrArg (fun z : ℂ => a * (z * ⟪w, f q⟫_ℂ)) (hphase q)
    · simp only [indicator_of_notMem hq, zero_smul, inner_zero_left]
  rw [he, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le Y.dial.pos.le,
    intervalIntegral.integral_const_mul]
  have hi := (innerSL ℂ w).intervalIntegral_comp_comm hm
  simp only [innerSL_apply_apply] at hi
  rw [hi]
  change _ = ⟪w, (((Real.sqrt T)⁻¹ : ℝ) : ℂ) • ∫ q in 0..T, g q⟫_ℂ
  rw [inner_smul_right, Complex.ofReal_inv]

private theorem postdriveCenteredCoefficient_on_band (Y : Engine E) (hR : 1 ≤ R) (lower : ℝ)
    (hdial : Y.dial = resonantDial R lower (zero_lt_one.trans_le hR))
    {v : ℝ × ℝ → E.kit.H.E} (hv : ContDiff ℝ 1 v) (s : ℝ)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hF : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
        fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    (j : Fin (dimension R Y.dial.T)) :
    let φ := postdriveClockVector Y.dial (zero_lt_one.trans_le hR) hv s
    let n := (j.val : ℤ) - resonantDialMode R lower
    ‖schmidtSlice (swapLegs Y.parts) (U.toContinuousLinearMap.adjoint φ) (ket j)‖ =
      ‖clockColumnCoefficient Y.dial.T Y.dial.pos (postdriveClockCentered Y.dial v s) n‖ := by
  let T := Y.dial.T
  let n := (j.val : ℤ) - resonantDialMode R lower
  let f q := postdriveClockProfile Y.dial v (s, q)
  let g q := cis (-modePrice T j.val * q) • f q
  let γ := cis (dialCenteredFreq T n * (T / 2))
  have hprice : central R + dialCenteredFreq T n = modePrice T j.val := by
    have hT : T = (resonantDial R lower (zero_lt_one.trans_le hR)).T := congrArg Dial.T hdial
    let j' : Fin (dimension R (resonantDial R lower (zero_lt_one.trans_le hR)).T) :=
      ⟨j.val, by simpa only [← hT] using j.isLt⟩
    simpa only [clockPhysicalFrequency, ← hT] using
      clockPhysicalFrequency_on_band (zero_lt_one.trans_le hR) lower j'
  have he (t : ℝ) :
      cis (-dialCenteredFreq T n * t) • postdriveClockCentered Y.dial v s t =
        γ • g (t + T / 2) := by
    change cis (-dialCenteredFreq T n * t) • (cis (-central R * (t + T / 2)) • f (t + T / 2)) =
      γ • (cis (-modePrice T j.val * (t + T / 2)) • f (t + T / 2))
    rw [smul_smul, smul_smul]
    congr 1
    unfold γ cis
    rw [← Complex.exp_add, ← Complex.exp_add, ← hprice]
    congr 1
    push_cast
    ring
  dsimp only
  rw [clockBandAdjoint_slice Y U hF _ f (postdriveClockVector_ae Y.dial _ hv s) j]
  have hhalf : -T / 2 < T / 2 := by have := Y.dial.pos; dsimp [T]; linarith
  rw [clockColumnCoefficient_eq_coeffOn Y.dial.pos _ hhalf, clockColumnCoeffOn_cis,
    show T / 2 - (-T / 2) = T by ring]
  change ‖(Real.sqrt T)⁻¹ • (∫ q in 0..T, g q)‖ =
    ‖(Real.sqrt T)⁻¹ • (∫ t in -T / 2..T / 2,
      cis (-dialCenteredFreq T n * t) • postdriveClockCentered Y.dial v s t)‖
  simp_rw [he]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_add_right,
    show -T / 2 + T / 2 = 0 by ring, show T / 2 + T / 2 = T by ring,
    smul_comm (Real.sqrt T)⁻¹ γ, norm_smul γ, show ‖γ‖ = 1 from physicalClock_cis_norm _, one_mul]

open private schmidt_sum_left from QG.Scalar.BlackHoles.Records.Memory.Schmidt
open private clockCoefficientNorm_sq clockCoefficientNorm_nonneg from QG.Scalar.BlackHoles.Records.Outgoing.ClockSpill

private theorem clockAdjoint_norm_sq (Y : Engine E) (l : Y.H.E) :
    ‖l‖ ^ 2 = ∑ j : Fin (dimension R Y.dial.T),
      ‖schmidtSlice (swapLegs Y.parts) l (ket j)‖ ^ 2 := by
  let J := swapLegs Y.parts
  let B := EuclideanSpace.basisFun (Fin (dimension R Y.dial.T)) ℂ
  have h (j : Fin (dimension R Y.dial.T)) :
      ((‖schmidtSlice J l (ket j)‖ ^ 2 : ℝ) : ℂ) = ev l (J.left.pull (outer (B j) (B j))) := by
    change _ = ev l (J.left.pull (outer (ket j) (ket j)))
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (schmidtSlice J l (ket j))).symm.trans
      (schmidtSlice_inner J l (ket j) (ket j))
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  change _ = ∑ j, ((‖schmidtSlice J l (ket j)‖ ^ 2 : ℝ) : ℂ)
  simp_rw [h]
  simp only [ev, ← inner_sum, ← sum_apply, schmidt_sum_left J B,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_pow]

private theorem centeredClockColumn_total (Y : Engine E) (hR : 1 ≤ R)
    {v : ℝ × ℝ → E.kit.H.E} (hv : ContDiff ℝ 1 v) {s : ℝ}
    (hs : s ∈ Icc (loadTime R) Y.stop) :
    let φ := postdriveClockVector Y.dial (zero_lt_one.trans_le hR) hv s
    HasSum (fun n => ‖clockColumnCoefficient Y.dial.T Y.dial.pos
      (postdriveClockCentered Y.dial v s) n‖ ^ 2) (‖φ‖ ^ 2) := by
  let T := Y.dial.T
  let f := postdriveClockCentered Y.dial v s
  let φ := postdriveClockVector Y.dial (zero_lt_one.trans_le hR) hv s
  have hab : -T / 2 < T / 2 := by have := Y.dial.pos; dsimp [T]; linarith
  have hperiod := postdriveClock_period_margin Y hR hs
  have hsupport := postdriveClockCentered_support Y hR hs v
  have hf : MemLp f 2 (volume.restrict (Ioc (-T / 2) (T / 2))) :=
    ((postdriveClockCentered_contDiff Y.dial hv s).continuous.memLp_of_hasCompactSupport
      (μ := volume) (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hsupport.trans Ioo_subset_Icc_self))).restrict _
  have h := hasSum_sq_clockColumnCoeffOn hab hf
  simp_rw [← clockColumnCoefficient_eq_coeffOn Y.dial.pos f hab] at h
  change HasSum _ (‖φ‖ ^ 2)
  convert h using 1
  change ‖φ‖ ^ 2 = ∫ t in -T / 2..T / 2, ‖f t‖ ^ 2
  have hfNorm (t : ℝ) : ‖f t‖ ^ 2 =
      ‖postdriveClockProfile Y.dial v (s, t + T / 2)‖ ^ 2 := by
    simp only [f, T, postdriveClockCentered, norm_smul, physicalClock_cis_norm, one_mul]
  simp_rw [hfNorm]
  rw [intervalIntegral.integral_comp_add_right (fun q => ‖postdriveClockProfile Y.dial v (s, q)‖ ^ 2) (T / 2),
    show -T / 2 + T / 2 = 0 by ring, show T / 2 + T / 2 = T by ring]
  have hzero (q : ℝ) (hq : q ∉ Ioc 0 T) : postdriveClockProfile Y.dial v (s, q) = 0 := by
    apply postdriveClockProfile_zero Y.dial (zero_lt_one.trans_le hR) v
    intro hq'
    exact hq ⟨by linarith [hq'.1, hperiod.1], by linarith [hq'.2, hperiod.2]⟩
  apply Complex.ofReal_injective
  have hφ : ((‖φ‖ ^ 2 : ℝ) : ℂ) = ⟪φ, φ⟫_ℂ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K φ).symm
  rw [hφ, L2.inner_def,
    intervalIntegral.integral_of_le Y.dial.pos.le, ← integral_indicator measurableSet_Ioc,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [postdriveClockVector_ae Y.dial _ hv s] with q hq
  change φ q = _ at hq
  rw [hq, inner_self_eq_norm_sq_to_K]
  by_cases hq' : q ∈ Ioc 0 T
  · rw [indicator_of_mem hq']
    simp
  · rw [indicator_of_notMem hq', hzero q hq']
    simp

/-- The abstract Fourier spill is exactly the omitted norm of the installed
clock on the original laboratory profile. The modulation and translation
change retained coefficients only by unit phases. -/
theorem postdriveClock_projection_spill (Y : Engine E) (hR : 1 ≤ R) (lower : ℝ)
    (hdial : Y.dial = resonantDial R lower (zero_lt_one.trans_le hR))
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hF : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
        fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    {v : ℝ × ℝ → E.kit.H.E} (hv : ContDiff ℝ 1 v) {s : ℝ}
    (hs : s ∈ Icc (loadTime R) Y.stop) :
    ‖(1 - projector U) (postdriveClockVector Y.dial (zero_lt_one.trans_le hR) hv s)‖ =
      clockSpillNorm R lower (clockColumnCoefficient Y.dial.T Y.dial.pos
        (postdriveClockCentered Y.dial v s)) := by
  let φ := postdriveClockVector Y.dial (zero_lt_one.trans_le hR) hv s
  let A := U.toContinuousLinearMap.adjoint
  let a := clockColumnCoefficient Y.dial.T Y.dial.pos (postdriveClockCentered Y.dial v s)
  let idx (j : Fin (dimension R Y.dial.T)) : ℤ := (j.val : ℤ) - resonantDialMode R lower
  have hIdx : Function.Injective idx := by
    intro i j hij
    apply Fin.ext
    change (i.val : ℤ) - _ = (j.val : ℤ) - _ at hij
    omega
  have hcomp : dialOmittedModes (resonantDialMode R lower) = (range idx)ᶜ := by
    have hT := congrArg Dial.T hdial
    exact (clockSpillIndices_eq (zero_lt_one.trans_le hR) lower).trans (by rw [← hT])
  have hr (j : Fin (dimension R Y.dial.T)) :
      ‖schmidtSlice (swapLegs Y.parts) (A φ) (ket j)‖ = ‖a (idx j)‖ :=
    postdriveCenteredCoefficient_on_band Y hR lower hdial hv s U hF j
  have hA : ‖A φ‖ ^ 2 = ∑' n : range idx, ‖a n‖ ^ 2 := by
    rw [clockAdjoint_norm_sq Y]; simp_rw [hr]
    rw [← (Equiv.ofInjective idx hIdx).tsum_eq (fun n : range idx => ‖a n‖ ^ 2)]
    simp [Equiv.ofInjective]
  have hP : ‖(1 - projector U) φ‖ ^ 2 = ‖φ‖ ^ 2 - ‖A φ‖ ^ 2 := by
    change ‖φ - U (A φ)‖ ^ 2 = _
    rw [norm_sub_sq (𝕜 := ℂ), U.norm_map]
    change _ - 2 * (⟪φ, U.toContinuousLinearMap (A φ)⟫_ℂ).re + _ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  change ‖(1 - projector U) φ‖ = clockCoefficientNorm _
  apply (sq_eq_sq₀ (norm_nonneg _) (clockCoefficientNorm_nonneg _)).mp
  rw [hP, clockCoefficientNorm_sq, hA]
  have hall : HasSum (fun n => ‖a n‖ ^ 2) (‖φ‖ ^ 2) := centeredClockColumn_total Y hR hv hs
  have hsum := (hall.summable.tsum_subtype_add_tsum_subtype_compl (range idx)).trans hall.tsum_eq
  rw [hcomp]
  linarith

/-- A smooth offset profile feeds the actual omitted-band term in the
autonomous comparison with the original rapid rate. -/
theorem postdriveClock_projection_spill_rapid (Y : Engine E) (hR : 1 ≤ R) (lower : ℝ)
    (hdial : Y.dial = resonantDial R lower (zero_lt_one.trans_le hR))
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hF : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
        fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    {v : ℝ × ℝ → E.kit.H.E} (hv : ∀ j : ℕ, ContDiff ℝ j v) {s : ℝ}
    (hs : s ∈ Icc (loadTime R) Y.stop) (N : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbudget :
      let T := Y.dial.T
      let f := postdriveClockCentered Y.dial v s
      let k := 32 * N + 30
      Real.sqrt (∫ t in -T / 2..T / 2, ‖iteratedDeriv k f t‖ ^ 2) ≤ M / width R ^ k ∧
      Real.sqrt (∫ t in -T / 2..T / 2, ‖iteratedDeriv (k + 1) f t‖ ^ 2) ≤
        M / width R ^ (k + 1)) :
    ‖(1 - projector U) (postdriveClockVector Y.dial (zero_lt_one.trans_le hR) (hv 1) s)‖ ≤
      M * R ^ (-(N : ℝ)) := by
  rw [postdriveClock_projection_spill Y hR lower hdial U hF (hv 1) hs]
  exact (postdriveClock_spill_rapid Y hR lower hdial hs hv N hM hbudget).1

end QG.Scalar.Records
