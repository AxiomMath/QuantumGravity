import QG.Scalar.Scattering.SoftLimits.Packets.SoftBoost
import QG.Scalar.Scattering.PhaseSpace.Submersion
import QG.Scalar.Scattering.LateTime.Waves.PairPolarMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Change of momentum and angular variables under a future timelike boost. -/

noncomputable section
open Function MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- Spatial part of the boost of a future null vector. -/
def boostMomentum (P : Four) (x : Space3) : Space3 := (boostTo P (nullVec x)).2

private theorem boostMomentum_norm (P : Four) (hP : ‖P.2‖ < P.1) (x : Space3) :
    ‖boostMomentum P x‖ = (P.1 * ‖x‖ + ⟪P.2, x⟫_ℝ) / invariantMass P :=
  (boostTo_null_energy P hP x).symm

private theorem boostMomentum_pos (P : Four) (hP : ‖P.2‖ < P.1) {x : Space3} (hx : x ≠ 0) :
    0 < ‖boostMomentum P x‖ := by
  rw [boostMomentum_norm P hP]
  apply div_pos _ (invariantMass_pos_of_future P hP)
  have hb := neg_le_of_abs_le (abs_real_inner_le_norm P.2 x)
  have hp := mul_pos (sub_pos.mpr hP) (norm_pos_iff.mpr hx)
  nlinarith only [hb, hp]

private theorem boostMomentum_zero (P : Four) : boostMomentum P 0 = 0 := by
  simp [boostMomentum, boostTo, nullVec]

private theorem boostMomentum_continuous (P : Four) : Continuous (boostMomentum P) := by
  unfold boostMomentum boostTo nullVec
  dsimp only
  fun_prop

private theorem invariantMass_flip (P : Four) :
    invariantMass (P.1, -P.2) = invariantMass P := by
  simp [invariantMass, minkowski]

theorem boostMomentum_flip_comp (P : Four) (hP : ‖P.2‖ < P.1) (x : Space3) :
    boostMomentum (P.1, -P.2) (boostMomentum P x) = x := by
  let m := invariantMass P
  let y := boostMomentum P x
  let s := ⟪P.2, x⟫_ℝ
  let a := (‖x‖ + s / (P.1 + m)) / m
  have hm := invariantMass_pos_of_future P hP
  change 0 < m at hm
  have hEm : 0 < P.1 + m := add_pos ((norm_nonneg _).trans_lt hP) hm
  have hm₂ : ‖P.2‖ ^ 2 = P.1 ^ 2 - m ^ 2 := by
    linarith [invariantMass_sq_of_future P hP]
  have hy : y = x + a • P.2 := rfl
  have hs : ⟪P.2, y⟫_ℝ = s + a * ‖P.2‖ ^ 2 := by
    rw [hy, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hn : ‖y‖ = (P.1 * ‖x‖ + s) / m := boostMomentum_norm P hP x
  have ha : (‖y‖ - ⟪P.2, y⟫_ℝ / (P.1 + m)) / m = a := by
    rw [hs, hn, hm₂]
    dsimp only [a]
    field_simp [hm.ne', hEm.ne']
    ring
  change y + ((‖y‖ + ⟪-P.2, y⟫_ℝ / (P.1 + invariantMass (P.1, -P.2))) /
    invariantMass (P.1, -P.2)) • -P.2 = x
  rw [invariantMass_flip, inner_neg_left, neg_div, ← sub_eq_add_neg, ha, hy, smul_neg, add_neg_cancel_right]

private theorem boostMomentum_inj (P : Four) (hP : ‖P.2‖ < P.1) :
    Injective (boostMomentum P) :=
  (show LeftInverse _ _ from boostMomentum_flip_comp P hP).injective

private theorem boostMomentum_surj (P : Four) (hP : ‖P.2‖ < P.1) :
    Surjective (boostMomentum P) := by
  intro y
  refine ⟨boostMomentum (P.1, -P.2) y, ?_⟩
  have h : ‖(P.1, -P.2).2‖ < (P.1, -P.2).1 := by simpa only [norm_neg] using hP
  simpa only [neg_neg] using boostMomentum_flip_comp (P.1, -P.2) h y

private theorem det_id_add_smulRight (a : Space3 →L[ℝ] ℝ) (v : Space3) :
    (ContinuousLinearMap.id ℝ Space3 + a.smulRight v).det = 1 + a v := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.det ((LinearMap.id : Space3 →ₗ[ℝ] Space3) + a.toLinearMap.smulRight v) = _
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id, LinearMap.toMatrix_smulRight,
    Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  calc
    _ = ∑ i, a (b.repr v i • b i) := by
      simp only [dotProduct, comp_apply, map_smul, smul_eq_mul, mul_comm]
      rfl
    _ = a v := by rw [← map_sum, b.sum_repr]

private def boostMomentumDeriv (P : Four) (x : Space3) : Space3 →L[ℝ] Space3 :=
  let m := invariantMass P
  let a := m⁻¹ • (innerSL ℝ (unitDirection x) + (P.1 + m)⁻¹ • innerSL ℝ P.2)
  ContinuousLinearMap.id ℝ Space3 + a.smulRight P.2

private theorem hasFDerivAt_boostMomentum (P : Four) {x : Space3} (hx : x ≠ 0) :
    HasFDerivAt (boostMomentum P) (boostMomentumDeriv P x) x := by
  let m := invariantMass P
  have hcoef := ((hasFDerivAt_norm_direction hx).add
    ((innerSL ℝ P.2).hasFDerivAt (x := x) |>.const_smul (P.1 + m)⁻¹)).const_smul m⁻¹
  have h := (hasFDerivAt_id x).add (hcoef.smul_const P.2)
  convert h using 1
  all_goals try rfl
  funext y
  change y + ((‖y‖ + ⟪P.2, y⟫_ℝ / (P.1 + m)) / m) • P.2 =
    y + (m⁻¹ * (‖y‖ + (P.1 + m)⁻¹ * ⟪P.2, y⟫_ℝ)) • P.2
  congr 2
  simp only [div_eq_mul_inv]
  ring

/-- The spatial Jacobian of the null boost is the ratio of outgoing to incoming energies. -/
private theorem det_boostMomentumDeriv (P : Four) (hP : ‖P.2‖ < P.1) {x : Space3} (hx : x ≠ 0) :
    (boostMomentumDeriv P x).det = ‖boostMomentum P x‖ / ‖x‖ := by
  let m := invariantMass P
  have hm := invariantMass_pos_of_future P hP
  change 0 < m at hm
  have hEm : 0 < P.1 + m := add_pos ((norm_nonneg _).trans_lt hP) hm
  have hm₂ : ‖P.2‖ ^ 2 = P.1 ^ 2 - m ^ 2 := by
    linarith [invariantMass_sq_of_future P hP]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [boostMomentumDeriv, det_id_add_smulRight, boostMomentum_norm P hP]
  simp only [smul_apply, add_apply, smul_eq_mul,
    innerSL_apply_apply, unitDirection, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hm₂]
  rw [show ⟪x, P.2⟫_ℝ = ⟪P.2, x⟫_ℝ from real_inner_comm _ _]
  change 1 + m⁻¹ * (‖x‖⁻¹ * ⟪P.2, x⟫_ℝ + (P.1 + m)⁻¹ * (P.1 ^ 2 - m ^ 2)) =
    (P.1 * ‖x‖ + ⟪P.2, x⟫_ℝ) / m / ‖x‖
  field_simp [hm.ne', hEm.ne', hnx]
  ring

theorem det_fderiv_boostMomentum (P : Four) (hP : ‖P.2‖ < P.1) {x : Space3} (hx : x ≠ 0) :
    (fderiv ℝ (boostMomentum P) x).det = ‖boostMomentum P x‖ / ‖x‖ := by
  rw [(hasFDerivAt_boostMomentum P hx).fderiv, det_boostMomentumDeriv P hP hx]

/-- Lorentz invariance of `d³p/(2‖p‖)` for nonnegative measurable tests. -/
theorem lintegral_boostMomentum (P : Four) (hP : ‖P.2‖ < P.1)
    (f : Space3 → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal ((2 * ‖x‖)⁻¹) * f (boostMomentum P x)) =
      ∫⁻ x, ENNReal.ofReal ((2 * ‖x‖)⁻¹) * f x := by
  let S := ({0} : Set Space3)ᶜ
  have hs : MeasurableSet S := (measurableSet_singleton _).compl
  have hi : boostMomentum P '' S = S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact norm_pos_iff.mp (boostMomentum_pos P hP hx)
    · intro hy
      obtain ⟨x, rfl⟩ := boostMomentum_surj P hP y
      refine ⟨x, ?_, rfl⟩
      intro hx
      rw [Set.mem_singleton_iff.mp hx, boostMomentum_zero] at hy
      exact hy rfl
  have H := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x hx => (hasFDerivAt_boostMomentum P (show x ≠ 0 from hx)).hasFDerivWithinAt)
    (boostMomentum_inj P hP).injOn (fun x => ENNReal.ofReal ((2 * ‖x‖)⁻¹) * f x)
  rw [hi] at H
  have hS : (volume : Measure Space3).restrict S = volume := restrict_compl_singleton _
  rw [← hS, H]
  apply setLIntegral_congr_fun hs
  intro x hx
  have hx₀ : x ≠ 0 := hx
  have hy := boostMomentum_pos P hP hx₀
  have hnx := norm_pos_iff.mpr hx₀
  dsimp only
  rw [det_boostMomentumDeriv P hP hx₀, abs_of_pos (div_pos hy hnx), ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg hy.le hnx.le)]
  congr 2
  field_simp [hy.ne', hnx.ne']

private theorem boostMomentum_smul (P : Four) {r : ℝ} (hr : 0 ≤ r) (x : Space3) :
    boostMomentum P (r • x) = r • boostMomentum P x := by
  let m := invariantMass P
  change r • x + ((‖r • x‖ + ⟪P.2, r • x⟫_ℝ / (P.1 + m)) / m) • P.2 =
    r • (x + ((‖x‖ + ⟪P.2, x⟫_ℝ / (P.1 + m)) / m) • P.2)
  rw [norm_smul, Real.norm_of_nonneg hr, real_inner_smul_right, smul_add, smul_smul]
  congr 2
  ring

private theorem norm_angle (n : Angle) : ‖n.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using n.property

private theorem angle_ne_zero (n : Angle) : n.val ≠ 0 := by
  exact norm_ne_zero_iff.mp (by rw [norm_angle]; norm_num)

private abbrev NonzeroMomentum := ↥(({0} : Set Space3)ᶜ)

private def polarDirection (x : NonzeroMomentum) : Angle :=
  (homeomorphUnitSphereProd Space3 x).1

private theorem polarDirection_continuous : Continuous polarDirection :=
  continuous_fst.comp (homeomorphUnitSphereProd Space3).continuous

private theorem polarDirection_angle (n : Angle) :
    polarDirection ⟨n.val, angle_ne_zero n⟩ = n := by
  apply Subtype.ext
  simp [polarDirection, homeomorphUnitSphereProd_apply_fst_coe]

private theorem polarDirection_smul (x : NonzeroMomentum) {r : ℝ} (hr : 0 < r) :
    polarDirection ⟨r • x.val, smul_ne_zero hr.ne' x.property⟩ = polarDirection x := by
  apply Subtype.ext
  rw [polarDirection, polarDirection, homeomorphUnitSphereProd_apply_fst_coe,
    homeomorphUnitSphereProd_apply_fst_coe]
  change ‖r • x.val‖⁻¹ • (r • x.val) = ‖x.val‖⁻¹ • x.val
  rw [norm_smul, Real.norm_of_nonneg hr.le, smul_smul]
  congr 1
  field_simp [hr.ne', norm_ne_zero_iff.mpr (show x.val ≠ 0 from x.property)]

/-- Direction of the boost of a rest-frame unit momentum. -/
def boostAngle (P : Four) (hP : ‖P.2‖ < P.1) (n : Angle) : Angle :=
  polarDirection ⟨boostMomentum P n.val, norm_pos_iff.mp (boostMomentum_pos P hP (angle_ne_zero n))⟩

theorem boostAngle_continuous (P : Four) (hP : ‖P.2‖ < P.1) : Continuous (boostAngle P hP) :=
  polarDirection_continuous.comp
    (((boostMomentum_continuous P).comp continuous_subtype_val).subtype_mk _)

/-- Lab-direction density for the pushforward of solid angle by the rest-to-lab boost. -/
def boostAngleDensity (P : Four) (n : Angle) : ℝ≥0∞ :=
  ENNReal.ofReal ((P.1 ^ 2 - ‖P.2‖ ^ 2) / (P.1 - ⟪P.2, n.val⟫_ℝ) ^ 2)

private theorem boostAngleDensity_measurable (P : Four) : Measurable (boostAngleDensity P) := by
  apply ENNReal.measurable_ofReal.comp
  fun_prop

private theorem lintegral_radial_cutoff (d : ℝ) (hd : 0 < d) (a : ℝ≥0∞) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / 2) *
      (Iic (1 : ℝ)).indicator (fun _ => a) (r * d) ∂volume) =
      ENNReal.ofReal (1 / 4 : ℝ) * (ENNReal.ofReal (d⁻¹ ^ 2) * a) := by
  have hI : Iic d⁻¹ ∩ Ioi (0 : ℝ) = Ioc 0 d⁻¹ := by
    ext r
    simp [and_comm]
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), (Iic d⁻¹).indicator (fun t => ENNReal.ofReal (t / 2) * a) r ∂volume := by
      apply lintegral_congr
      intro r
      have he : r * d ≤ 1 ↔ r ≤ d⁻¹ := by rw [← one_div, le_div_iff₀ hd]
      by_cases hr : r ≤ d⁻¹ <;> simp [indicator, hr, he]
    _ = ∫⁻ r in Ioc (0 : ℝ) d⁻¹, ENNReal.ofReal (r / 2) * a ∂volume := by
      rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hI]
    _ = _ := by
      have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r / 2)) := by fun_prop
      rw [lintegral_mul_const _ hm, ← ofReal_integral_eq_lintegral_ofReal]
      · rw [← intervalIntegral.integral_of_le (inv_nonneg.mpr hd.le), intervalIntegral.integral_div,
          integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        congr 2
        ring
      · exact ((continuous_id.div_const 2).intervalIntegrable 0 d⁻¹).1
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact div_nonneg hr.1.le (by norm_num)

private theorem lintegral_leg_radial_cutoff {F : Space3 → ℝ≥0∞} (hF : Measurable F)
    (d : Angle → ℝ) (hd : ∀ n, 0 < d n) (a : Angle → ℝ≥0∞)
    (hFpolar : ∀ (n : Angle) (r : ℝ), 0 < r →
      F (r • n.val) = (Iic (1 : ℝ)).indicator (fun _ => a n) (r * d n)) :
    (∫⁻ x, ENNReal.ofReal ((2 * ‖x‖)⁻¹) * F x ∂volume) =
      ENNReal.ofReal (1 / 4 : ℝ) *
        (∫⁻ n, ENNReal.ofReal ((d n)⁻¹ ^ 2) * a n ∂solid) := by
  have hw : Measurable (fun x : Space3 => ENNReal.ofReal ((2 * ‖x‖)⁻¹)) := by fun_prop
  have hm : Measurable (fun x : Space3 => ENNReal.ofReal ((2 * ‖x‖)⁻¹) * F x) := hw.mul hF
  rw [lintegral_momentum_polar hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun n => ?_
  rw [← lintegral_radial_cutoff (d n) (hd n) (a n)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hp : 0 < r := hr
  dsimp only
  rw [hFpolar n r hp, norm_smul, norm_angle, mul_one, Real.norm_of_nonneg hp.le, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 2
  field_simp [hp.ne']

/-- Rest-to-lab aberration pushes solid angle to the lab measure with density
`(P.1² − ‖P.2‖²)/(P.1 − ⟪P.2,n⟫)²`. -/
theorem map_boostAngle_solid (P : Four) (hP : ‖P.2‖ < P.1) :
    Measure.map (boostAngle P hP) solid = solid.withDensity (boostAngleDensity P) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (boostAngle_continuous P hP).measurable,
    lintegral_withDensity_eq_lintegral_mul _ (boostAngleDensity_measurable P) hg]
  let Q : Four := (P.1, -P.2)
  have hQ : ‖Q.2‖ < Q.1 := by simpa only [Q, norm_neg] using hP
  let d : Angle → ℝ := fun n => ‖boostMomentum Q n.val‖
  have hd (n : Angle) : 0 < d n := boostMomentum_pos Q hQ (angle_ne_zero n)
  let G : Space3 → ℝ≥0∞ := Function.extend (Subtype.val : NonzeroMomentum → Space3)
    (g ∘ polarDirection) (fun _ => 0)
  have hG : Measurable G := (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl)
    |>.measurable_extend (hg.comp polarDirection_continuous.measurable) measurable_const
  have hG_at (x : NonzeroMomentum) : G x.val = g (polarDirection x) :=
    Subtype.val_injective.extend_apply (g ∘ polarDirection) _ x
  have hG_smul (x : NonzeroMomentum) {r : ℝ} (hr : 0 < r) : G (r • x.val) = g (polarDirection x) :=
    (hG_at ⟨r • x.val, smul_ne_zero hr.ne' x.property⟩).trans (congrArg g (polarDirection_smul x hr))
  let T := {x : Space3 | ‖boostMomentum Q x‖ ≤ 1}
  have hT : MeasurableSet T := measurableSet_Iic.preimage (boostMomentum_continuous Q).norm.measurable
  let F := T.indicator G
  have hF : Measurable F := hG.indicator hT
  have hFpolar (n : Angle) (r : ℝ) (hr : 0 < r) :
      F (r • n.val) = (Iic (1 : ℝ)).indicator (fun _ => g n) (r * d n) := by
    have he : (r • n.val) ∈ T ↔ r * d n ≤ 1 := by
      change ‖boostMomentum Q (r • n.val)‖ ≤ 1 ↔ _
      rw [boostMomentum_smul Q hr.le, norm_smul, Real.norm_of_nonneg hr.le]
    have hG' := hG_smul ⟨n.val, angle_ne_zero n⟩ hr
    rw [polarDirection_angle] at hG'
    by_cases h : r * d n ≤ 1 <;> simp [F, indicator, he, h, hG']
  have hFpolarBoost (n : Angle) (r : ℝ) (hr : 0 < r) :
      F (boostMomentum P (r • n.val)) =
        (Iic (1 : ℝ)).indicator (fun _ => g (boostAngle P hP n)) (r * 1) := by
    have he : boostMomentum P (r • n.val) ∈ T ↔ r ≤ 1 := by
      change ‖boostMomentum Q (boostMomentum P (r • n.val))‖ ≤ 1 ↔ _
      rw [boostMomentum_flip_comp P hP, norm_smul, Real.norm_of_nonneg hr.le, norm_angle, mul_one]
    have hG' : G (boostMomentum P (r • n.val)) = g (boostAngle P hP n) := by
      rw [boostMomentum_smul P hr.le]
      exact hG_smul ⟨boostMomentum P n.val,
        norm_pos_iff.mp (boostMomentum_pos P hP (angle_ne_zero n))⟩ hr
    by_cases h : r ≤ 1 <;> simp [F, indicator, he, h, hG']
  have hL := lintegral_leg_radial_cutoff (hF.comp (boostMomentum_continuous P).measurable)
    (fun _ => 1) (fun _ => one_pos) _ hFpolarBoost
  have hR := lintegral_leg_radial_cutoff hF d hd g hFpolar
  have h := (hL.symm.trans (lintegral_boostMomentum P hP F)).trans hR
  have hh := congrArg (fun t : ℝ≥0∞ => ENNReal.ofReal 4 * t) h
  simp only [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) * (1 / 4) = 1 by norm_num, ENNReal.ofReal_one, one_mul, inv_one, one_pow] at hh
  refine hh.trans (lintegral_congr fun n => ?_)
  have hkn : d n = (P.1 - ⟪P.2, n.val⟫_ℝ) / invariantMass P := by
    change ‖boostMomentum Q n.val‖ = _
    rw [boostMomentum_norm Q hQ]
    simp [Q, invariantMass_flip, sub_eq_add_neg]
  simp only [hkn, inv_div, div_pow, invariantMass_sq_of_future P hP, boostAngleDensity,
    Pi.mul_apply]

/-- The same angular transport with the canonical two-body phase-space normalization. -/
theorem map_boostAngle_phaseTwo (P : Four) (hP : ‖P.2‖ < P.1) :
    Measure.map (boostAngle P hP) phaseTwo = phaseTwo.withDensity (boostAngleDensity P) := by
  rw [phaseTwo, Measure.map_smul _ (boostAngle_continuous P hP).measurable.aemeasurable,
    map_boostAngle_solid P hP, withDensity_smul_measure]

end QG.Scalar.Scattering
