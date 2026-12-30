import QG.Scalar.Geometry.Radial.Mesh.RadialMeshStageInstallPhysical
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactNativeEuler

/-! A uniform local spectral moment for compact continuation sets. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace ENNReal Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Laboratory QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private retainedIndex from QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows
open private installed_window_coefficients from QG.Scalar.Geometry.Radial.Mesh.RadialMeshInstalledMoment

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

local instance radialCompactMeshMomentLocal1 : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance radialCompactMeshMomentLocal2 : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩


variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The original retained windows have a common first spectral moment on
every compact date set. The bound is in the local Fourier-Lebesgue
coefficient quadrature and holds for every active ratio and placement
of norm at most the native band. -/
theorem continuation_compact_native_physical_firstMoment (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) (s : Schedule) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ I, ∀ j R, active R j → ∀ a : Space3, ‖a‖ ≤ s.band j →
      let W := nativeRadialMeshWindows s j
      letI : Fact (0 < W.period) := ⟨W.period_pos⟩
      let coefficient (i : Fin W.count) (q : RadialMeshIndex) :=
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
          ‖radialMeshCoefficient W.period (W.left i)
            (fun k => W.window i k • DS.translate a (native R j (A.y t)) k sc) q‖ ^ 2
      (∀ i, Summable (coefficient i)) ∧
        Real.sqrt (∑ i, ∑' q, coefficient i q) ≤ C * s.band j ^ 5 := by
  obtain ⟨C, hC, hProfiles⟩ := continuation_compact_native_radial_euler A hI
  obtain ⟨D, hD, hχ⟩ := logMeshWindow_deriv_bound
  let κ := Real.sqrt (2 * Real.log 2) * 16 / Real.sqrt units.hbar
  let B := κ * C
  let V := ‖(memLp_const (p := 2) (1 : ℂ) (μ := radialMeshMeasure 2)).toLp
    (fun _ => (1 : ℂ))‖
  let Q := (2 / (2 * Real.pi)) ^ 2 * (D + 3 * Real.log 2) ^ 2 + 16
  let K := Real.sqrt (Q * (4 * B * V)^2 * 8)
  have hB : 0 ≤ B := by dsimp [B, κ]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨K, Real.sqrt_nonneg _, fun t ht j R hAct a ha => ?_⟩
  obtain ⟨F, hF, hNative⟩ := hProfiles t ht
  let b := s.band j
  let z := native R j (A.y t)
  let L := R / r j
  let W := nativeRadialMeshWindows s j
  let c := Real.sqrt (2 * Real.log 2) * L ^ 2 / Real.sqrt units.hbar
  let F' (u : ℝ) := c • F u
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  have hR := active_ratio R j hAct
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) hR.1
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcB : c ≤ κ := by
    have hL2 : L^2 ≤ 16 := (pow_le_pow_left₀ hL.le hR.2 2).trans_eq (by norm_num)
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
    filter_upwards [hNative R j hAct] with k hk
    change z k sc = _ at hk
    rw [hk]
    change (L^2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • F (L * ‖k‖) =
      ((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ‖k‖)⁻¹) • c • F (L * ‖k‖)
    rw [smul_smul]
    congr 1
    have hp : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    dsimp only [c]
    field_simp [(Real.sqrt_pos.mpr hp).ne']
  have hz : Amplitude z := (continuation_active_native_fourier A t R j hAct).1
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

end QG.Scalar.Geometry
