import QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGram
import QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitIsometry
import QG.Scalar.Measurements.Area.Focusing.AreaFocus
import Mathlib.Algebra.Order.Chebyshev

/-! The logit profile of each original angular coefficient and its Dirichlet value. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff ENNReal

namespace QG.Scalar.Measurements.Area.Resolvent

open private interiorJacobian_pos interiorPullback_integral from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGram
open private areaLogit_interior_image from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleMixedGram
open private areaOrbit_band from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private modular_term_summable from QG.Scalar.Measurements.Area.Focusing.AreaFocus

/-- The Jacobian of the positive projective chart, expressed in radius. -/
def logitBandWeight (I : Band) (r : ℝ) : ℝ := (r - I.A) * (I.B - r) / (I.B - I.A)

private abbrev radius (I : Band) := areaLogitRadius I.A I.B 1
private abbrev jacobian (I : Band) := areaLogitJacobian I.A I.B 1

private theorem radius_contDiff (I : Band) : ContDiff ℝ ∞ (radius I) := by
  unfold radius areaLogitRadius areaProjectiveRadius
  exact (contDiff_const.add (contDiff_const.mul (contDiff_const.mul Real.contDiff_exp))).div
    (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)) (fun _ => by positivity)

private theorem weight_radius (I : Band) (u : ℝ) : logitBandWeight I (radius I u) = jacobian I u := by
  unfold logitBandWeight radius jacobian areaLogitRadius areaProjectiveRadius areaLogitJacobian
  have h : I.B - I.A ≠ 0 := sub_ne_zero.mpr (areaOrbit_band I).ne'
  field_simp [show 1 + 1 * Real.exp u ≠ 0 by positivity, h]
  ring

private theorem radius_leftInverse (I : Band) (u : ℝ) :
    Real.log ((radius I u - I.A) / (I.B - radius I u)) = u := by
  simpa only [radius, areaLogitRadius, one_mul, Real.log_exp] using
    congrArg Real.log (areaProjectiveRadius_coordinate (areaOrbit_band I)
      (u := Real.exp u) (by positivity))

private theorem logit_compact_support {I : Band} {K : Set ℝ} (hK : IsCompact K)
    (hKI : K ⊆ I.range) {g : ℝ → ℝ} (hg : tsupport g ⊆ K) :
    HasCompactSupport (g ∘ radius I) := by
  let l (r : ℝ) := Real.log ((r - I.A) / (I.B - r))
  have hl : ContinuousOn l K := by
    have hnum : ContinuousOn (fun r : ℝ => r - I.A) K := continuous_id.sub continuous_const |>.continuousOn
    have hden : ContinuousOn (fun r : ℝ => I.B - r) K := continuous_const.sub continuous_id |>.continuousOn
    exact (hnum.div hden (fun r hr => (sub_pos.mpr (hKI hr).2).ne')).log
      (fun r hr => (div_pos (sub_pos.mpr (hKI hr).1) (sub_pos.mpr (hKI hr).2)).ne')
  refine HasCompactSupport.intro (hK.image_of_continuousOn hl) fun u hu => ?_
  change g (radius I u) = 0
  by_contra hne
  exact hu ⟨radius I u, hg (subset_tsupport g hne), radius_leftInverse I u⟩

/-- The unchanged angular coefficient in the positive radial logit chart. -/
def modeLogitTest {I : Band} {Y : Profile} (hY : smoothList Y I.range) (j : ModeIndex) :
    AreaMonopoleLogitTest :=
  ⟨Y j ∘ radius I, by
    obtain ⟨K, hK, hKI, hSupp⟩ := hY.1
    exact logit_compact_support hK hKI (hSupp j),
    (contDiff_infty.mpr (hY.2.1 j)).comp (radius_contDiff I)⟩

private theorem deriv_modeLogit {I : Band} {Y : Profile} (hY : smoothList Y I.range)
    (j : ModeIndex) (u : ℝ) : deriv (modeLogitTest hY j).1 u =
      deriv (Y j) (radius I u) * jacobian I u := by
  have hg := (hY.2.1 j 1).differentiable (by norm_num) (radius I u)
  exact (hg.hasDerivAt.comp u (areaLogitRadius_deriv I.A I.B 1 u (by positivity))).deriv

/-- The logit Dirichlet integral is the original modular integrand for each mode. -/
theorem modeLogitTest_dirichlet {I : Band} {Y : Profile} (hY : smoothList Y I.range)
    (j : ModeIndex) : (∫ u, |deriv (modeLogitTest hY j).1 u| ^ 2) =
      ∫ r in I.A..I.B, logitBandWeight I r * (deriv (Y j) r)^2 := by
  rw [intervalIntegral.integral_of_le (areaOrbit_band I).le, ← restrict_Ioo_eq_restrict_Ioc,
    interiorPullback_integral (areaOrbit_band I)]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  change |deriv (modeLogitTest hY j).1 u|^2 =
    jacobian I u * (logitBandWeight I (radius I u) * (deriv (Y j) (radius I u))^2)
  rw [deriv_modeLogit hY j u, sq_abs, weight_radius]
  ring

/-- The angular sum of the logit Dirichlet integrals is the exact radial modular cost. -/
theorem modeLogitTest_dirichlet_sum {I : Band} {Y : Profile} (hY : smoothList Y I.range) :
    Summable (fun j => ∫ u, |deriv (modeLogitTest hY j).1 u| ^ 2) ∧
      (∑' j, ∫ u, |deriv (modeLogitTest hY j).1 u| ^ 2) = modular I Y := by
  simp_rw [modeLogitTest_dirichlet hY]
  exact ⟨modular_term_summable hY, rfl⟩

private theorem iterate_support {g : ℝ → ℝ} (k : ℕ) : tsupport (iteratedDeriv k g) ⊆ tsupport g := by
  induction k with
  | zero => simp
  | succ k h => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans h

private theorem compact_deriv_sq_integrable {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (k : ℕ) : Integrable (fun r => (iteratedDeriv k g r) ^ 2) := by
  apply ((hg.continuous_iteratedDeriv k (by simp)).pow 2).integrable_of_hasCompactSupport
  simp_rw [pow_two]
  exact (hs.mono' ((subset_tsupport _).trans (iterate_support k))).mul_left

private def SobolevFamily (K : Set ℝ) (Y : Profile) : Prop :=
  (∀ j, ContDiff ℝ ∞ (Y j) ∧ tsupport (Y j) ⊆ K) ∧
    ∀ k, Summable (fun j => ∫ r, (iteratedDeriv k (Y j) r)^2)

private theorem sobolevFamily_of_smoothList {I : Band} {Y : Profile} (hY : smoothList Y I.range)
    {K : Set ℝ} (hK : IsCompact K) (hSupp : ∀ j, tsupport (Y j) ⊆ K) : SobolevFamily K Y := by
  have hgi (j : ModeIndex) := contDiff_infty.mpr (hY.2.1 j)
  refine ⟨fun j => ⟨hgi j, hSupp j⟩, fun k => ?_⟩
  have h := hY.2.2 k 0
  simp only [pow_zero, one_mul] at h
  refine (ENNReal.summable_toReal h.ne).congr fun j => ?_
  have hs : HasCompactSupport (Y j) := hK.of_isClosed_subset isClosed_closure (hSupp j)
  have hi := compact_deriv_sq_integrable (hgi j) hs k
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

private theorem sobolevFamily_deriv {K : Set ℝ} {Y : Profile} (hY : SobolevFamily K Y) :
    SobolevFamily K (fun j => deriv (Y j)) := by
  refine ⟨fun j => ⟨contDiff_infty_iff_deriv.mp ((hY.1 j).1) |>.2, tsupport_deriv_subset.trans (hY.1 j).2⟩, fun k => ?_⟩
  simpa only [iteratedDeriv_succ'] using hY.2 (k+1)

set_option maxHeartbeats 800000 in
private theorem sobolevFamily_mul {K : Set ℝ} {Y : Profile} (hK : IsCompact K)
    (hY : SobolevFamily K Y) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    SobolevFamily K (fun j r => a r * Y j r) := by
  have hSupp (j : ModeIndex) : tsupport (fun r => a r * Y j r) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro r hr
    by_contra h
    apply hr
    change a r * Y j r = 0
    rw [show Y j r = 0 from not_not.mp (fun hne => h ((hY.1 j).2 (subset_tsupport _ hne))), mul_zero]
  refine ⟨fun j => ⟨ha.mul (hY.1 j).1, hSupp j⟩, fun k => ?_⟩
  let M (i : ℕ) (r : ℝ) := (k.choose i : ℝ) * iteratedDeriv i a r
  have hM (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ K, |M i r| ≤ B := by
    have hc : Continuous (fun r => |M i r|) :=
      ((ha.continuous_iteratedDeriv i (by simp)).const_mul _).abs
    obtain ⟨B, hB⟩ := hK.bddAbove_image hc.continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun r hr => (hB ⟨r, hr, rfl⟩).trans (le_max_right _ _)⟩
  choose B hB₀ hB using hM
  let F (j : ModeIndex) (i : ℕ) (r : ℝ) := B i ^ 2 * (iteratedDeriv (k-i) (Y j) r)^2
  have hle (j : ModeIndex) (r : ℝ) : (iteratedDeriv k (fun r => a r * Y j r) r)^2 ≤
      (k+1 : ℝ) * ∑ i ∈ Finset.range (k+1), F j i r := by
    by_cases hr : r ∈ K
    · rw [iteratedDeriv_fun_mul (ha.of_le (by simp)).contDiffAt ((hY.1 j).1.of_le (by simp)).contDiffAt]
      let G (i : ℕ) := M i r * iteratedDeriv (k-i) (Y j) r
      change (∑ i ∈ Finset.range (k+1), G i)^2 ≤ _
      have hC := pow_sum_le_card_mul_sum_pow (s := Finset.range (k+1)) (f := fun i => |G i|)
        (fun i _ => abs_nonneg (G i)) 1
      simp only [Finset.card_range, Nat.cast_add, Nat.cast_one, pow_one] at hC
      calc
        _ = |∑ i ∈ Finset.range (k+1), G i|^2 := (sq_abs _).symm
        _ ≤ (∑ i ∈ Finset.range (k+1), |G i|)^2 :=
          pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _
        _ ≤ _ := hC.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
          dsimp only [G, F]
          rw [sq_abs, mul_pow]
          exact mul_le_mul_of_nonneg_right
            ((sq_abs (M i r)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hB i r hr) _))
            (sq_nonneg _)) (by positivity))
    · have h₀ : iteratedDeriv k (fun r => a r * Y j r) r = 0 :=
        not_not.mp (fun hne => hr (hSupp j (iterate_support k (subset_tsupport _ hne))))
      rw [h₀, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
  have hi (j : ModeIndex) (i : ℕ) : Integrable (F j i) :=
    (compact_deriv_sq_integrable (hY.1 j).1 (hK.of_isClosed_subset isClosed_closure (hY.1 j).2)
      (k-i)).const_mul _
  have hsum : Summable (fun j => (k+1 : ℝ) * ∑ i ∈ Finset.range (k+1), ∫ r, F j i r) := by
    apply Summable.mul_left
    apply summable_sum
    intro i _
    simp only [F, integral_const_mul]
    exact (hY.2 (k-i)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) hsum
  have hj := compact_deriv_sq_integrable (ha.mul (hY.1 j).1)
    (hK.of_isClosed_subset isClosed_closure (hSupp j)) k
  have hG : Integrable (fun r => ∑ i ∈ Finset.range (k+1), F j i r) := integrable_finsetSum _ fun i _ => hi j i
  have hle' := integral_mono hj (hG.const_mul (k+1 : ℝ)) (hle j)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi j i)] at hle'
  exact hle'

private theorem weight_pos {I : Band} {r : ℝ} (hr : r ∈ I.range) : 0 < logitBandWeight I r :=
  div_pos (mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)) (sub_pos.mpr (areaOrbit_band I))

private theorem weight_smooth (I : Band) : ContDiff ℝ ∞ (logitBandWeight I) := by
  unfold logitBandWeight
  fun_prop

private def radialLogitDeriv (I : Band) (g : ℝ → ℝ) (r : ℝ) :=
  logitBandWeight I r * deriv g r

private def radialLogitIterate (I : Band) (Y : Profile) : ℕ → Profile
  | 0 => Y
  | k+1 => fun j => radialLogitDeriv I (radialLogitIterate I Y k j)

private theorem radialLogitIterate_sobolev {I : Band} {Y : Profile} {K : Set ℝ}
    (hK : IsCompact K) (hY : SobolevFamily K Y) (k : ℕ) : SobolevFamily K (radialLogitIterate I Y k) := by
  induction k with
  | zero => exact hY
  | succ k h => exact sobolevFamily_mul hK (sobolevFamily_deriv h) (weight_smooth I)

private theorem iteratedDeriv_modeLogit {I : Band} {Y : Profile} (hY : smoothList Y I.range)
    (k : ℕ) (j : ModeIndex) : iteratedDeriv k (modeLogitTest hY j).1 =
      radialLogitIterate I Y k j ∘ radius I := by
  obtain ⟨K, hK, _, hSupp⟩ := hY.1
  have hYS := sobolevFamily_of_smoothList hY hK hSupp
  induction k with
  | zero => rfl
  | succ k h =>
    rw [iteratedDeriv_succ, h]
    funext u
    let g := radialLogitIterate I Y k j
    have hg : Differentiable ℝ g := ((radialLogitIterate_sobolev hK hYS k).1 j).1.differentiable (by simp)
    have h := ((hg (radius I u)).hasDerivAt.comp u
      (areaLogitRadius_deriv I.A I.B 1 u (by positivity))).deriv
    change deriv (g ∘ radius I) u = logitBandWeight I (radius I u) * deriv g (radius I u)
    rw [h, weight_radius, mul_comm]

private theorem logit_pullback_sq_bound {I : Band} {K : Set ℝ} (hK : IsCompact K)
    (hKI : K ⊆ I.range) : ∃ C : ℝ, ∀ (g : ℝ → ℝ), Continuous g → tsupport g ⊆ K →
      (∫ u, (g (radius I u))^2) ≤ C * ∫ r, (g r)^2 := by
  have hc : ContinuousOn (fun r => (logitBandWeight I r)⁻¹) K :=
    (weight_smooth I).continuous.continuousOn.inv₀ (fun r hr => (weight_pos (hKI hr)).ne')
  obtain ⟨D, hD⟩ := hK.bddAbove_image hc
  let C := max 0 D
  refine ⟨C, fun g hg hSupp => ?_⟩
  have hC (r : ℝ) (hr : r ∈ K) : (logitBandWeight I r)⁻¹ ≤ C :=
    (hD ⟨r, hr, rfl⟩).trans (le_max_right _ _)
  have hgc := logit_compact_support hK hKI hSupp
  have hcon : Continuous (g ∘ radius I) := hg.comp (radius_contDiff I).continuous
  have hgs : HasCompactSupport (fun u => (g (radius I u)) ^ 2) := by
    simp_rw [pow_two]
    exact hgc.mul_left
  have hgi : Integrable (fun u => (g (radius I u)) ^ 2) :=
    (hcon.pow 2).integrable_of_hasCompactSupport hgs
  have hJs : Continuous (jacobian I) := by
    unfold jacobian areaLogitJacobian
    exact (continuous_const.mul (continuous_const.mul Real.continuous_exp)).div
      ((continuous_const.add (continuous_const.mul Real.continuous_exp)).pow 2) (fun _ => by positivity)
  have hJi : Integrable (fun u => jacobian I u * (g (radius I u)) ^ 2) :=
    (hJs.mul (hcon.pow 2)).integrable_of_hasCompactSupport hgs.mul_left
  have hRadial : Integrable (fun r => (g r)^2) := by
    apply (hg.pow 2).integrable_of_hasCompactSupport
    simp_rw [pow_two]
    exact (show HasCompactSupport g from hK.of_isClosed_subset isClosed_closure hSupp).mul_left
  calc
    _ ≤ ∫ u, C * (jacobian I u * (g (radius I u))^2) := by
      apply integral_mono hgi (hJi.const_mul _)
      intro u
      change (g (radius I u))^2 ≤ C * (jacobian I u * (g (radius I u))^2)
      by_cases hu : radius I u ∈ K
      · have hu₁ : 1 ≤ C * jacobian I u := by
          rw [← weight_radius]
          exact (inv_le_iff_one_le_mul₀ (weight_pos (hKI hu))).mp (hC _ hu)
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) hu₁
      · have hz : g (radius I u) = 0 := not_not.mp (fun hne => hu (hSupp (subset_tsupport _ hne)))
        simp [hz]
    _ = C * ∫ r in Ioo I.A I.B, (g r)^2 := by
      rw [integral_const_mul, interiorPullback_integral (areaOrbit_band I)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hRadial
      (ae_of_all _ fun _ => sq_nonneg _)) (le_max_left _ _)

/-- Every fixed logit derivative order is square summable across the literal angular list. -/
theorem modeLogitTest_derivative_summable {I : Band} {Y : Profile} (hY : smoothList Y I.range)
    (k : ℕ) : Summable (fun j => ∫ u, (iteratedDeriv k (modeLogitTest hY j).1 u)^2) := by
  obtain ⟨K, hK, hKI, hSupp⟩ := hY.1
  obtain ⟨C, hC⟩ := logit_pullback_sq_bound hK hKI
  have hYS := radialLogitIterate_sobolev (I := I) hK (sobolevFamily_of_smoothList hY hK hSupp) k
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_)
    ((hYS.2 0).mul_left C)
  rw [iteratedDeriv_modeLogit hY, iteratedDeriv_zero]
  exact hC _ (hYS.1 j).1.continuous (hYS.1 j).2

end QG.Scalar.Measurements.Area.Resolvent
