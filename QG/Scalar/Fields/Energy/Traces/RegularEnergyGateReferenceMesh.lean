import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshReference
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedDepthSchedule

/-! Reference mesh estimates on the compact scale families of the fitted energy gate. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate FourierTransform InnerProductSpace ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule r units)
open QG.Scalar.Geometry QG.Scalar.Laboratory
open private physicalEnergy physicalEnergy_eq physicalEnergy_continuousOn
  from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private compactPhysicalEnergyEuler native_normalization from QG.Scalar.Geometry.Radial.Mesh.RadialCompactNativeEuler
open private real_amplitude_smul from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private retainedIndex from QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows
open private installed_window_coefficients from QG.Scalar.Geometry.Radial.Mesh.RadialMeshInstalledMoment
open private toEnergy_native_ae from QG.Scalar.Geometry.CalibrationNative.NativeFreeLowSlope
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart
open private energy_translate from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local instance : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance gateReferenceFourierPeriod : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem gateRatio_pos {H L : ℝ} (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H) :
    0 < L := (inv_pos.mpr (zero_lt_one.trans_le hH)).trans_le hL.1

private theorem gateNative_amplitude (A : Continuation g J) (t R : ℝ) (j : ℕ)
    (hL : 0 < R / r j) : Amplitude (native R j (A.y t)) :=
  real_amplitude_smul _ (dilate_valid hL (continuation_scalar_reference_fourier A t).1)

private theorem gateDilate_fourier_bound {H L : ℝ} (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H)
    {m : ℕ} {y : Amp} (hy : X m y) :
    X m (dilate L y) ∧ xNorm m (dilate L y) ≤ H ^ m * xNorm m y := by
  have hp : 0 < L := gateRatio_pos hH hL
  let w (k : Space3) := bracket (L⁻¹ • k) ^ m
  have hw : Measurable w := by dsimp [w, bracket]; fun_prop
  have hInv : L⁻¹ ≤ H := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (zero_lt_one.trans_le hH)) hL.1
  have hBracket (k : Space3) : 0 ≤ ScalarModel.bracket k := Real.sqrt_nonneg _
  have hSq (k : Space3) : ScalarModel.bracket k ^ 2 = 1 + ‖k‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hb (k : Space3) : |w k| ≤ H ^ m * bracket k ^ m := by
    have hb' : bracket (L⁻¹ • k) ≤ H * bracket k := by
      apply (sq_le_sq₀ (hBracket _) (mul_nonneg (zero_le_one.trans hH) (hBracket k))).mp
      rw [mul_pow, hSq (L⁻¹ • k), hSq k, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        mul_pow]
      have hh := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hInv 2) (sq_nonneg ‖k‖)
      have hHsq := one_le_pow₀ hH (n := 2)
      nlinarith only [hh, hHsq]
    change |ScalarModel.bracket (L⁻¹ • k) ^ m| ≤ _
    rw [abs_of_nonneg (pow_nonneg (hBracket _) _), ← mul_pow]
    exact pow_le_pow_left₀ (hBracket _) hb' _
  have he : xWeight m (dilate L y) = dilate L (weightedAmp y w) := by
    funext k i
    simp only [xWeight, weightedAmp, Pi.smul_apply, dilate, w, smul_smul, inv_mul_cancel₀ hp.ne',
      one_smul, Complex.real_smul]
    ring
  obtain ⟨hv, hn⟩ := weighted_amplitude_of_X hy hw hb
  refine ⟨?_, ?_⟩
  · change Amplitude (xWeight m (dilate L y))
    rw [he]
    exact dilate_valid hp hv
  · simpa only [xNorm, he, normAmp, dilate_pair hp] using hn

private theorem gateNative_energy (A : Continuation g J) (t R : ℝ) (j m : ℕ)
    {H : ℝ} (hH : 1 ≤ H) (hL : R / r j ∈ Icc H⁻¹ H) :
    let z := native R j (A.y t)
    X m (toEnergy units z) ∧
      xNorm m (toEnergy units z) ≤ (Real.sqrt H * H ^ m) * xNorm m (A.y t) := by
  intro z
  have hPos : 0 < R / r j := gateRatio_pos hH hL
  have hR : 0 < R := (div_pos_iff_of_pos_right (show 0 < r j by unfold r; positivity)).mp hPos
  have hEnergy := toEnergy_native_ae hR j (A.y t)
  obtain ⟨hX, hNorm⟩ := gateDilate_fourier_bound hH hL ((A.lift t).2.1 m)
  refine ⟨(amplitude_congr (xWeight_congr hEnergy)).mpr (x_smul _ hX), ?_⟩
  change xNorm m (toEnergy units (native R j (A.y t))) ≤ _
  rw [xNorm_eq_of_ae m hEnergy, xNorm_smul _ hX, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  exact mul_le_mul (Real.sqrt_le_sqrt hL.2) hNorm (xNorm_nonneg _ _) (Real.sqrt_nonneg _)

private theorem gateNative_scalar (A : Continuation g J) (t R : ℝ) (j : ℕ)
    (hL : 0 < R / r j) : ScalarOnly (native R j (A.y t)) := by
  have hAE := (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae (A.lift t).1
  filter_upwards [hAE] with k hk
  intro i l
  change ((R / r j) • dilate (R / r j) (toAmp units (A.y t))) k (tt i l) = 0
  have he : A.y t ((R / r j) • k) (tt i l) = 0 := hk i l
  simp [dilate, toAmp, weightedAmp, he]

private theorem gateTranslated_scalar {z : Amp} (hz : ScalarOnly z) (a : Space3) :
    ScalarOnly (DS.translate a z) := by
  filter_upwards [hz] with k hk
  intro i l
  simp [DS.translate, hk i l]

private theorem gateScalarEnergy_eq {z : Amp} (hz : ScalarOnly z) :
    toEnergy units (scalar z) =ᵐ[volume] toEnergy units z := by
  filter_upwards [hz] with k hk
  funext i
  rcases i with ⟨i, l⟩ | ⟨⟩
  · change _ = Real.sqrt (units.hbar * ‖k‖) • z k (tt i l)
    rw [hk i l, smul_zero]
    change Real.sqrt (units.hbar * ‖k‖) • (0 : ℂ) = 0
    exact smul_zero _
  · rfl

private theorem gateCompact_native_radial_euler (A : Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∃ F : ℝ → ℂ,
      (∀ u > 0, ContDiffAt ℝ 1 F u ∧ ‖F u‖ ≤ C ∧ ‖u • deriv F u‖ ≤ C) ∧
      ∀ (R : ℝ) (j : ℕ), 0 < R / r j →
        ∀ᵐ k ∂(volume : Measure Space3),
          native R j (A.y t) k sc =
            ((R / r j) ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) •
              F ((R / r j) * ‖k‖) := by
  obtain ⟨C, hC, hEuler⟩ := compactPhysicalEnergyEuler A hK
  refine ⟨C, hC, fun t ht => ?_⟩
  let E := physicalEnergy (A.y t)
  let v := axis (0 : Axis)
  let F (u : ℝ) := E (u • v)
  have hv : ‖v‖ = 1 := by simp [v, axis, EuclideanSpace.single, PiLp.norm_single]
  obtain ⟨w, _, _, hrad, hws, hwae⟩ := continuation_scalar_fourier_representative A t
  let W (k : Space3) := Real.sqrt (units.hbar * ‖k‖) • w k sc
  have hAE : E =ᵐ[volume] W := by
    filter_upwards [physicalEnergy_eq A t, hwae, Measure.ae_ne volume (0 : Space3)] with k hk hw hn
    have hs : Real.sqrt (units.hbar * ‖k‖) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hn))).ne'
    change physicalEnergy (A.y t) k = Real.sqrt (units.hbar * ‖k‖) • w k sc
    rw [hk]
    rw [hw]
    change _ = Real.sqrt (units.hbar * ‖k‖) •
      (Real.sqrt (units.hbar * ‖k‖))⁻¹ • A.y t k sc
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hW (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ 1 W k := by
    have hn : ContDiffAt ℝ 1 (fun x : Space3 => ‖x‖) k := contDiffAt_norm ℝ hk
    have hp := (contDiffAt_const (c := units.hbar)).mul hn
    exact (hp.sqrt (mul_pos units.quantum (norm_pos_iff.mpr hk)).ne').smul (hws k hk 1)
  have hEq : EqOn E W ({0}ᶜ : Set Space3) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hAE) isClosed_singleton.isOpen_compl
      (physicalEnergy_continuousOn A t)
      (fun k hk => (hW k hk).continuousAt.continuousWithinAt)
  have hRad (k : Space3) (hk : k ≠ 0) : E k = F ‖k‖ := by
    have hvk : ‖‖k‖ • v‖ = ‖k‖ := by simp only [norm_smul, Real.norm_of_nonneg (norm_nonneg k), hv, mul_one]
    have hvk' : ‖k‖ • v ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [hvk]
      exact norm_ne_zero_iff.mpr hk
    change E k = E (‖k‖ • v)
    rw [hEq (show k ∈ ({0}ᶜ : Set Space3) from hk),
      hEq (show ‖k‖ • v ∈ ({0}ᶜ : Set Space3) from hvk')]
    simp only [W, hvk, hrad _ _ hvk.symm]
  refine ⟨F, ?_, fun R j hL => ?_⟩
  · intro u hu
    obtain ⟨hb, d, hd, hdb⟩ := hEuler t ht v hv u hu
    have hNonzero (s : ℝ) (hs : 0 < s) : s • v ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hs.le]
      exact hs.ne'
    have he : (fun q : ℝ => W (q • v)) =ᶠ[𝓝 u] F := by
      filter_upwards [Ioi_mem_nhds hu] with q hq using
        (hEq (show q • v ∈ ({0}ᶜ : Set Space3) from hNonzero q hq)).symm
    refine ⟨?_, hb, hd.deriv.symm ▸ hdb⟩
    have hRay : ContDiffAt ℝ 1 (fun q : ℝ => q • v) u := by fun_prop
    have hWV : ContDiffAt ℝ 1 (fun q : ℝ => W (q • v)) u := by
      have hComp := (hW (u • v) (hNonzero u hu)).comp u hRay
      simpa only [Function.comp_def] using hComp
    exact hWV.congr_of_eventuallyEq he.symm
  · let L := R / r j
    have hQ := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne'
    filter_upwards [hQ.ae (physicalEnergy_eq A t), Measure.ae_ne volume (0 : Space3)] with k he hk
    have hn := norm_pos_iff.mpr hk
    have hLk : L • k ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_smul, Real.norm_of_nonneg hL.le]
      exact (mul_pos hL hn).ne'
    rw [native_normalization R j _ k hL hn, ← he]
    change (L ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • E (L • k) = _
    rw [hRad _ hLk, norm_smul, Real.norm_of_nonneg hL.le]

private theorem gateCompact_native_firstMoment (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H) :
    ∃ C ≥ (0 : ℝ), ∀ (s : Schedule), ∀ t ∈ I, ∀ (j : ℕ) (R : ℝ), R / r j ∈ Icc H⁻¹ H → ∀ a : Space3, ‖a‖ ≤ s.band j →
      let W := nativeRadialMeshWindows s j
      letI : Fact (0 < W.period) := ⟨W.period_pos⟩
      let coefficient (i : Fin W.count) (q : RadialMeshIndex) :=
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
          ‖radialMeshCoefficient W.period (W.left i)
            (fun k => W.window i k • DS.translate a (native R j (A.y t)) k sc) q‖ ^ 2
      (∀ i, Summable (coefficient i)) ∧
        Real.sqrt (∑ i, ∑' q, coefficient i q) ≤ C * s.band j ^ 5 := by
  obtain ⟨C, hC, hProfiles⟩ := gateCompact_native_radial_euler A hI
  obtain ⟨D, hD, hχ⟩ := logMeshWindow_deriv_bound
  let κ := Real.sqrt (2 * Real.log 2) * H ^ 2 / Real.sqrt units.hbar
  let B := κ * C
  let V := ‖(memLp_const (p := 2) (1 : ℂ) (μ := radialMeshMeasure 2)).toLp
    (fun _ => (1 : ℂ))‖
  let Q := (2 / (2 * Real.pi)) ^ 2 * (D + 3 * Real.log 2) ^ 2 + 16
  let K := Real.sqrt (Q * (4 * B * V)^2 * 8)
  have hB : 0 ≤ B := by dsimp [B, κ]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨K, Real.sqrt_nonneg _, fun s t ht j R hAct a ha => ?_⟩
  obtain ⟨F, hF, hNative⟩ := hProfiles t ht
  let b := s.band j
  let z := native R j (A.y t)
  let L := R / r j
  let W := nativeRadialMeshWindows s j
  let c := Real.sqrt (2 * Real.log 2) * L ^ 2 / Real.sqrt units.hbar
  let F' (u : ℝ) := c • F u
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  have hL : 0 < L := gateRatio_pos hH hAct
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcB : c ≤ κ := by
    have hL2 : L^2 ≤ H^2 := pow_le_pow_left₀ hL.le hAct.2 2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hF' (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ 1 F' u ∧ ‖F' u‖ ≤ B ∧ ‖u • deriv F' u‖ ≤ B := by
    obtain ⟨hs, hb, hd⟩ := hF u hu
    refine ⟨hs.const_smul c, ?_, ?_⟩
    · change ‖c • F u‖ ≤ B
      rw [norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_mul hcB hb (norm_nonneg _) (by dsimp [κ]; positivity)
    · change ‖u • deriv (fun q => c • F q) u‖ ≤ B
      rw [deriv_fun_const_smul _ (hs.differentiableAt (by norm_num)),
        smul_comm u c, norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_mul hcB hd (norm_nonneg _) (by dsimp [κ]; positivity)
  have hNative' : ∀ᵐ k ∂(volume : Measure Space3), z k sc =
      ((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ‖k‖)⁻¹) • F' (L * ‖k‖) := by
    filter_upwards [hNative R j hL] with k hk
    change z k sc = _ at hk
    rw [hk]
    change (L^2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • F (L * ‖k‖) =
      ((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ‖k‖)⁻¹) • c • F (L * ‖k‖)
    rw [smul_smul]
    congr 1
    have hp : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    dsimp only [c]
    field_simp [(Real.sqrt_pos.mpr hp).ne']
  have hz : Amplitude z := gateNative_amplitude A t R j hL
  let Mq (i : Fin W.count) (q : RadialMeshIndex) :=
    (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
      ‖radialMeshCoefficient W.period (W.left i)
        (fun k => W.window i k • DS.translate a z k sc) q‖ ^ 2
  have hLocal (i : Fin W.count) : Summable (Mq i) ∧
      ∑' q, Mq i q ≤ Q * (B * nativeRadialMeshWindowRadius s j i * (2*b^2)^2 * V)^2 := by
    let m := (retainedIndex s j i).val
    obtain ⟨k, hLeft, hWindow, hRadius⟩ := nativeRadialMeshWindow_unwrap s j i
    have hmk : k = m := by
      have hl : W.left i = (m : ℝ) / 2 - 1 := rfl
      rw [hl] at hLeft
      exact_mod_cast (show (k : ℝ) = m by linarith)
    subst k
    have hUpper : logMeshWindowRadius m ≤ 2*b := by
      apply hRadius
      rw [show (m : ℝ) / 2 + 3/8 - (m : ℝ) / 2 = 3/8 by ring]
      norm_num
    have hS : 1 ≤ 2*b^2 := by nlinarith [one_le_pow₀ hb (n := 2)]
    have hScale : logMeshWindowRadius m * ‖a‖ ≤ 2*b^2 := by
      calc
        _ ≤ (2*b)*b := mul_le_mul hUpper ha (norm_nonneg _) (by positivity)
        _ = _ := by ring
    obtain ⟨hPm, hSm, hBm⟩ := radialMeshPlacedWindow_firstMoment hL hB hD hF' hχ m a hS hScale
    have he (q : RadialMeshIndex) := installed_window_coefficients i m hLeft hWindow hz a L F' hNative' hPm q
    have hEq : Mq i = fun q =>
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
          ‖(radialMeshProductBasis 2).repr (hPm.toLp _) q‖^2 := by
      funext q
      exact congrArg (fun w : ℂ =>
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 * ‖w‖^2) (he q)
    rw [hEq]
    exact ⟨hSm, hBm⟩
  refine ⟨fun i => (hLocal i).1, ?_⟩
  change Real.sqrt (∑ i, ∑' q, Mq i q) ≤ K * b^5
  have hSum : (∑ i, ∑' q, Mq i q) ≤ Q * (4*B*V)^2 * (8*b^2) * b^8 := by
    calc
      _ ≤ ∑ i, Q * (B * nativeRadialMeshWindowRadius s j i * (2*b^2)^2 * V)^2 :=
        Finset.sum_le_sum (fun i _ => (hLocal i).2)
      _ = (Q * (4*B*V)^2 * b^8) * ∑ i, nativeRadialMeshWindowRadius s j i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := by
        rw [mul_right_comm _ (8*b^2)]
        exact mul_le_mul_of_nonneg_left (nativeRadialMeshWindowRadius_sum_sq s j) (by positivity)
  calc
    _ ≤ Real.sqrt (Q * (4*B*V)^2 * (8*b^2) * b^8) := Real.sqrt_le_sqrt hSum
    _ = _ := by
      rw [show Q * (4*B*V)^2 * (8*b^2) * b^8 = (Q * (4*B*V)^2 * 8) * (b^5)^2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private theorem gateNative_infrared_of_pointwise (A : Continuation g J)
    (t R : ℝ) (s : Schedule) (j : ℕ) (hR : 0 < R / r j) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ k ∂(volume : Measure Space3), 0 < ‖k‖ → ‖k‖ ≤ 1 →
      ‖native R j (A.y t) k sc‖ ≤ C * (1 + |Real.log ‖k‖|) / Real.sqrt ‖k‖)
    (a : Space3) :
    lpNorm ({k : Space3 | ‖k‖ < (r j ^ s.m j)⁻¹}.indicator
      (fun k => DS.translate a (native R j (A.y t)) k sc)) 2 volume ≤
      (3 * C * Real.sqrt (∫ x, shellMajorant 0 x ^ 2)) *
        ((1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j) := by
  have hValid := amplitude_translated (gateNative_amplitude A t R j hR) a
  have hNorm (k : Space3) : ‖DS.translate a (native R j (A.y t)) k sc‖ =
      ‖native R j (A.y t) k sc‖ := by
    simp only [DS.translate, smul_eq_mul, Pi.smul_apply, norm_mul,
      show ∀ x : ℝ, ‖cis x‖ = 1 from Complex.norm_exp_I_mul_ofReal, one_mul]
  have hPoint : ∀ᵐ k ∂(volume : Measure Space3), 0 < ‖k‖ → ‖k‖ ≤ 1 →
      ‖DS.translate a (native R j (A.y t)) k sc‖ ≤
        C * (1 + |Real.log ‖k‖|) / Real.sqrt ‖k‖ := by
    filter_upwards [hf] with k hk
    rwa [hNorm]
  have hTail := scalar_dyadic_infrared_tail_of_pointwise _ (j * s.m j) hC
    (hValid.1 sc).aestronglyMeasurable hPoint
  have hDyad : (2 : ℝ) ^ (j * s.m j) = r j ^ s.m j := pow_mul _ _ _
  have hr : (1 : ℝ) ≤ r j := one_le_pow₀ (by norm_num)
  simp only [hDyad] at hTail
  rw [Real.log_inv, abs_neg, Real.log_pow,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hr)),
    mul_comm ((r j ^ s.m j)⁻¹), ← div_eq_mul_inv] at hTail
  exact hTail

private theorem gateCompact_native_infrared_envelope (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ I, ∀ (R : ℝ) (j : ℕ), R / r j ∈ Icc H⁻¹ H →
      ∀ᵐ k ∂(volume : Measure Space3), 0 < ‖k‖ →
        ‖native R j (A.y t) k sc‖ ≤ C / Real.sqrt ‖k‖ := by
  obtain ⟨C, hC, hF⟩ := gateCompact_native_radial_euler A hI
  refine ⟨H ^ 2 * C / Real.sqrt units.hbar, by positivity, fun t ht R j hR => ?_⟩
  obtain ⟨F, hb, hf⟩ := hF t ht
  let L := R / r j
  have hLpos : 0 < L := gateRatio_pos hH hR
  have hLpow : L ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hLpos.le hR.2 2
  filter_upwards [hf R j hLpos] with k hk hkn
  rw [hk, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (H ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) * C := by
      gcongr
      exact (hb _ (mul_pos hLpos hkn)).2.1
    _ = _ := by ring

/-- Native scalar Fourier-Lebesgue L² error on every active dyad after a
single late-stage threshold. The high-frequency input is an explicit
uniform bound on the original order-`p` Fourier energy. -/
private theorem gateCompact_native_projection_of_xNorm (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H)
    {p : ℕ} (hp : p ≤ 27) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ t ∈ I, xNorm p (A.y t) ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ (s : Schedule) (j : ℕ),
      (1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j ≤ 2 / s.band j ^ p →
      ∀ t ∈ I, ∀ (R : ℝ), R / r j ∈ Icc H⁻¹ H →
      ∀ a : Space3, ‖a‖ ≤ s.band j →
        let z := DS.translate a (native R j (A.y t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          C / s.band j ^ p := by
  obtain ⟨C₀, hC₀, hE⟩ := gateCompact_native_infrared_envelope A hI hH
  obtain ⟨C₁, hC₁, hM⟩ := gateCompact_native_firstMoment A hI hH
  let C₂ := 3 * C₀ * Real.sqrt (∫ x, shellMajorant 0 x ^ 2)
  let C₃ := Real.sqrt H * H ^ p * B / Real.sqrt units.hbar
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  refine ⟨2 * C₂ + C₃ + C₁, by positivity, fun s j hIR t ht R hR a ha => ?_⟩
  let z := DS.translate a (native R j (A.y t))
  let b := s.band j
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hz : Amplitude z := amplitude_translated (gateNative_amplitude A t R j (gateRatio_pos hH hR)) a
  obtain ⟨hSum, hMom⟩ := hM s t ht j R hR a ha
  have hLow := gateNative_infrared_of_pointwise A t R s j (gateRatio_pos hH hR) hC₀
    (by
      filter_upwards [hE t ht R j hR] with k hk hkn _
      exact (hk hkn).trans (div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg hC₀ (abs_nonneg (Real.log ‖k‖))]) (Real.sqrt_nonneg _))) a
  have hLow' := hLow.trans (mul_le_mul_of_nonneg_left hIR hC₂)
  have hEnergy := gateNative_energy A t R j p hH hR
  have hScalarEnergy := gateScalarEnergy_eq (gateNative_scalar A t R j (gateRatio_pos hH hR))
  have hXS : X p (toEnergy units (scalar (native R j (A.y t)))) :=
    (amplitude_congr (xWeight_congr hScalarEnergy)).mpr hEnergy.1
  have hHigh := (scalar_translated_high_tail_le hb p hXS a).trans
    (div_le_div_of_nonneg_right
      ((xNorm_eq_of_ae p hScalarEnergy).le.trans
        (hEnergy.2.trans (mul_le_mul_of_nonneg_left (hX t ht) (by positivity))))
      (by positivity))
  have hError := nativeRadialPhysicalProject_scalar_error_le z hz hb₀ hSum
  refine hError.trans ?_
  have hTrunc : C₁ * b ^ 5 / b ^ (32 : ℕ) ≤ C₁ / b ^ p := by
    calc
      _ ≤ C₁ * b ^ 5 / b ^ (p + 5) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hb (by omega))
      _ = _ := by rw [pow_add]; field_simp
  calc
    _ ≤ C₂ * (2 / b ^ p) + (Real.sqrt H * H ^ p * B) / (Real.sqrt units.hbar * b ^ p) +
        C₁ / b ^ p :=
      add_le_add (add_le_add hLow' hHigh)
        ((div_le_div_of_nonneg_right hMom (by positivity)).trans hTrunc)
    _ = _ := by
      dsimp only [C₃, b]
      rw [← mul_div_assoc, mul_comm C₂ 2, ← div_div, ← add_div, ← add_div]

/-- The common native error bound on a compact continuation set, with
the energy bound derived from the physical slice decay. Order eight
in particular pays for an inverse-band order-seven chart width. -/
private theorem gateCompact_native_projection (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H) {p : ℕ} (hp : p ≤ 27) :
    ∃ C ≥ (0 : ℝ), ∀ (s : Schedule) (j : ℕ),
      (1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j ≤ 2 / s.band j ^ p →
      ∀ t ∈ I, ∀ (R : ℝ), R / r j ∈ Icc H⁻¹ H →
      ∀ a : Space3, ‖a‖ ≤ s.band j →
        let z := DS.translate a (native R j (A.y t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          C / s.band j ^ p := by
  obtain ⟨B, hB, hX⟩ := continuation_compact_xNorm_bound A hI p
  exact gateCompact_native_projection_of_xNorm A hI hH hp hB hX

/-- Uniform reference projection in the full Fourier energy norm over
a compact continuation date set and a fixed compact interval of positive
dilations. The stage and translation use the installed native mesh. -/
private theorem continuation_compact_gate_reference_mesh_of_infrared (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H)
    (m q : ℕ) (hp : m + 1 + q ≤ 27) :
    ∃ C ≥ (0 : ℝ), ∀ (s : Schedule) (j : ℕ),
      (1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j ≤ 2 / s.band j ^ (m + 1 + q) →
      ∀ t ∈ I, ∀ (R : ℝ), R / r j ∈ Icc H⁻¹ H → ∀ a : Space3, ‖a‖ ≤ s.band j →
      let z := DS.translate a (native R j (A.y t))
      let e := nativeRadialPhysicalProject s j z - z
      X m (toEnergy units e) ∧ xNorm m (toEnergy units e) ≤ C / s.band j ^ q := by
  obtain ⟨K, hK, hMesh⟩ := gateCompact_native_projection A hI hH hp
  obtain ⟨B, hB, hBnd⟩ := continuation_compact_xNorm_bound A hI (m + q)
  let M := 3 ^ m * (2 * Real.sqrt units.hbar)
  let D := Real.sqrt H * H ^ (m + q)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨M * K + D * B, add_nonneg (mul_nonneg hM hK) (mul_nonneg hD hB), ?_⟩
  intro s j hIR t ht R hL a ha z e
  have hb : 1 ≤ s.band j := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  let b := s.band j
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hL₀ := gateRatio_pos hH hL
  have hz := amplitude_translated (gateNative_amplitude A t R j hL₀) a
  have hs := gateTranslated_scalar (gateNative_scalar A t R j hL₀) a
  have hAmp : normAmp e ≤ K / b ^ (m + 1 + q) := by
    change normAmp (nativeRadialPhysicalProject s j z - z) ≤ _
    rw [regularEnergyPrepared_native_meshError_scalar s j hz hs]
    exact hMesh s j hIR t ht R hL a ha
  have hNat := gateNative_energy A t R j (m + q) hH hL
  have hZ : X (m + q) (toEnergy units z) := by
    change X (m + q) (toEnergy units (DS.translate a (native R j (A.y t))))
    rw [energy_translate]
    exact X_translate hNat.1 a
  have hNorm : xNorm (m + q) (toEnergy units z) ≤ D * B := by
    change xNorm (m + q) (toEnergy units (DS.translate a (native R j (A.y t)))) ≤ _
    rw [energy_translate, xNorm_translate]
    exact hNat.2.trans (mul_le_mul_of_nonneg_left (hBnd t ht) hD)
  obtain ⟨hErrX, hErr⟩ := nativeRadialPhysicalProject_reference_energy_le s j m q hz hZ
  refine ⟨hErrX, hErr.trans ?_⟩
  change M * b ^ (m + 1) * normAmp e + (2 * b)⁻¹ ^ q * xNorm (m + q) (toEnergy units z) ≤
    (M * K + D * B) / b ^ q
  have hInv : (2 * b)⁻¹ ≤ b⁻¹ :=
    inv_anti₀ hb₀ (le_mul_of_one_le_left hb₀.le (by norm_num))
  calc
    _ ≤ M * b ^ (m + 1) * (K / b ^ (m + 1 + q)) + b⁻¹ ^ q * (D * B) :=
      add_le_add (mul_le_mul_of_nonneg_left hAmp (mul_nonneg hM (pow_nonneg hb₀.le _)))
        (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg (by norm_num) hb₀.le)) hInv q)
          hNorm (xNorm_nonneg _ _) (pow_nonneg (inv_nonneg.mpr hb₀.le) _))
    _ = _ := by
      rw [pow_add, inv_pow, add_div]
      field_simp [hb₀.ne']
      ring

/-- The full Fourier-energy estimate holds eventually on every schedule.
The constant is chosen before the schedule. -/
theorem continuation_compact_gate_reference_mesh (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H)
    (m q : ℕ) (hp : m + 1 + q ≤ 27) :
    ∃ C ≥ (0 : ℝ), ∀ s : Schedule, ∀ᶠ j in atTop, ∀ t ∈ I, ∀ (R : ℝ),
      R / r j ∈ Icc H⁻¹ H → ∀ a : Space3, ‖a‖ ≤ s.band j →
      let z := DS.translate a (native R j (A.y t))
      let e := nativeRadialPhysicalProject s j z - z
      X m (toEnergy units e) ∧ xNorm m (toEnergy units e) ≤ C / s.band j ^ q := by
  obtain ⟨C, hC, hMesh⟩ := continuation_compact_gate_reference_mesh_of_infrared A hI hH m q hp
  exact ⟨C, hC, fun s => (radial_mesh_infrared_rate s (m + 1 + q)).mono (hMesh s)⟩

/-- One constant per depth, uniformly for both reference branches on the
compact gate date and dilation ranges. A single late-stage threshold
works for every depth. -/
theorem exists_regularEnergyGate_reference_mesh {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (k : ℕ) (H : ℕ → ℝ) (hH : ∀ n, 1 ≤ H n)
    (m q : ℕ) (hp : m + 1 + q ≤ 27) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ s : Schedule, ∀ᶠ j in atTop, ∀ n : ℕ,
        ∀ i : Bool, ∀ t ∈ regularEnergyActivationDates a (n + k) i,
        ∀ (R : ℝ), R / r j ∈ Icc (H n)⁻¹ (H n) →
        ∀ x : Space3, ‖x‖ ≤ s.band j →
          let z := DS.translate x (native R j ((a.ref i).evolution.y t))
          let e := nativeRadialPhysicalProject s j z - z
          X m (toEnergy units e) ∧ xNorm m (toEnergy units e) ≤ C n / s.band j ^ q := by
  have hCompact (n : ℕ) (i : Bool) : IsCompact (regularEnergyActivationDates a (n + k) i) :=
    isCompact_Icc
  choose C hC hMesh using fun n i =>
    continuation_compact_gate_reference_mesh_of_infrared (a.ref i).evolution (hCompact n i) (hH n) m q hp
  refine ⟨fun n => max (C n false) (C n true), fun n => (hC n false).trans (le_max_left _ _), fun s => ?_⟩
  filter_upwards [radial_mesh_infrared_rate s (m + 1 + q)] with j hIR n i t ht R hL x hx z e
  have hCap : C n i ≤ max (C n false) (C n true) := by cases i <;> simp
  have hb : 1 ≤ s.band j := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  obtain ⟨hX, hNorm⟩ := hMesh n i s j hIR t ht R hL x hx
  exact ⟨hX, hNorm.trans (div_le_div_of_nonneg_right hCap (pow_nonneg (zero_le_one.trans hb) _))⟩

end QG.Scalar.Fields
