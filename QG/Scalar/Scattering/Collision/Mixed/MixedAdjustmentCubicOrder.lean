import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentCoupledLipschitz
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPhysicalSlope

/-! Absorb the isolated secant once the two-crossing contribution has its real leading term. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private exists_isolatedMixedUniform from QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentCoupledLipschitz
open private profile_zero orderedSG_control_small unadjustedPoint coe_unadjustedMixedRestReading
  mixedAdjustmentIsolated_zero_eq from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornLimit
open private weightedAngularColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
open private BoundedFibreKernel.scale from QG.Scalar.Scattering.Collision.Angular.AngularOperator
open private mixedAdjustmentIsolatedDefect_zero_of_profile_zero
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private abs_re_inner_le from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornSecant

private abbrev MixedReadout := Lp ℂ 2 (angularPhase.prod angularPhase)

/-- On the exact product measure an imaginary angular kernel and a real
two-crossing kernel have zero real pairing. -/
theorem mixedReadout_re_inner_eq_zero_of_imaginary_real (x w : MixedReadout)
    (hx : ∀ᵐ z ∂angularPhase.prod angularPhase, (x z).re = 0)
    (hw : ∀ᵐ z ∂angularPhase.prod angularPhase, (w z).im = 0) :
    (⟪x,w⟫_ℂ).re = 0 := by
  rw [L2.inner_def]
  change RCLike.re (∫ z, ⟪x z, w z⟫_ℂ ∂angularPhase.prod angularPhase) = _
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) x w)]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hx, hw] with z hz hw
  change ((w z) * star (x z)).re = 0
  simp [Complex.mul_re, hz, hw]

/-- The linear term of the actual isolated generator, with the angular
weight and mass normalization taken on the canonical product measure. -/
def mixedAdjustmentIsolatedLinear (A : CollisionData) (c : Constants) (t : PositiveMassParameter) :
    MixedReadout :=
  t.val⁻¹ • weightedAngularColumn (BoundedFibreKernel.scale Complex.I (orderedGeneratorFibre c A t t.property))

private theorem coe_mixedAdjustmentIsolatedLinear (A : CollisionData) (c : Constants)
    (t : PositiveMassParameter) :
    ⇑(mixedAdjustmentIsolatedLinear A c t) =ᵐ[angularPhase.prod angularPhase] fun z =>
      t.val⁻¹ • (physicalMixedDeflectionWeight z *
        (Complex.I * orderedSG c A t z.1.1 z.2.1 z.1.2 z.2.2)) := by
  let K := BoundedFibreKernel.scale Complex.I (orderedGeneratorFibre c A t t.property)
  filter_upwards [Lp.coeFn_smul t.val⁻¹ (weightedAngularColumn K),
    (deflectionWeighted_memLp K).coeFn_toLp] with z hs hk
  change (mixedAdjustmentIsolatedLinear A c t) z = _ at hs
  rw [hs, Pi.smul_apply]
  change t.val⁻¹ • (weightedAngularColumn K) z = _
  rw [show (weightedAngularColumn K) z = _ from hk]
  rfl

theorem ae_mixedAdjustmentIsolatedLinear_re_eq_zero (A : CollisionData) (c : Constants)
    (t : PositiveMassParameter) :
    ∀ᵐ z ∂angularPhase.prod angularPhase, (mixedAdjustmentIsolatedLinear A c t z).re = 0 := by
  filter_upwards [coe_mixedAdjustmentIsolatedLinear A c t] with z hz
  have him := (Complex.conj_eq_iff_im.mp (orderedSG_real c A t.property z.1.1 z.2.1 z.1.2 z.2.2))
  rw [hz, physicalMixedDeflectionWeight]
  simp [Complex.mul_re, Complex.mul_im, him]

private theorem log_two_div_sq_le {t : ℝ} (ht : 0 < t) :
    1 + Real.log (2/t)^2 ≤ (1 + |Real.log 2|)^2 * (1 + |Real.log t|)^2 := by
  rw [← mul_pow]
  have hTri : |Real.log 2 - Real.log t| ≤ |Real.log 2| + |Real.log t| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (Real.log 2) 0 (Real.log t)
  have h := hTri.trans
    (show |Real.log 2| + |Real.log t| ≤ (1+|Real.log 2|)*(1+|Real.log t|)-1
      by nlinarith [mul_nonneg (abs_nonneg (Real.log 2)) (abs_nonneg (Real.log t))])
  rw [Real.log_div (by norm_num) ht.ne']
  have ha := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|Real.log 2-Real.log t|)
    (show 1+|Real.log 2-Real.log t| ≤ (1+|Real.log 2|)*(1+|Real.log t|) by linarith) 2
  refine le_trans ?_ ha
  nlinarith [sq_abs (Real.log 2-Real.log t), abs_nonneg (Real.log 2-Real.log t)]

/-- The isolated nonlinear part costs one mass power times two logarithms
after normalization. The screens are retained in the linear term. -/
theorem exists_mixedAdjustmentIsolatedLinear_error_le (A : CollisionData) (c : Constants) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {T : ℝ} (t : PositiveMassParameter), t.val < ε →
      ‖mixedAdjustmentIsolated A c (0 : MixedAdjustmentTrial T) t - mixedAdjustmentIsolatedLinear A c t‖ ≤
        C * t.val * (1 + |Real.log t.val|)^2 := by
  obtain ⟨e, he, S, W, hS, hW, hcontrol⟩ := orderedSG_control_small A c
  let E (t : ℝ) := 36 * (S * (t * (1 + Real.log (2/t)^2)))
  have hSmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), E t ≤ 1 := by
    simpa only [E] using (((tendsto_mixedSchurScale_zero.const_mul S).const_mul 36).eventually
      (Iic_mem_nhds (by simpa only [mul_zero] using (zero_lt_one : (0 : ℝ) < 1))))
  have hRange : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 e := Ioc_mem_nhdsGT he
  obtain ⟨ε, hε, hLocal⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hRange.and hSmall)
  let C := mixedAngularNormFactor * W * (2*36*S) * (1 + |Real.log 2|)^2
  have hFactor := mixedAngularNormFactor_nonneg
  refine ⟨ε, hε, C, by dsimp [C]; positivity, ?_⟩
  intro T t ht
  have ht0 : 0 < t.val := t.property
  obtain ⟨hRange, hE⟩ := hLocal (show t.val ∈ Ioo 0 ε from ⟨ht0, ht⟩)
  have hE0 : 0 ≤ E t := by dsimp [E]; positivity
  have hExp : Real.exp (E t) - 1 ≤ 2 * E t :=
    (le_abs_self _).trans (by
      simpa only [abs_of_nonneg hE0] using Real.abs_exp_sub_one_le (x := E t) (by rwa [abs_of_nonneg hE0]))
  obtain ⟨R, hR⟩ := hcontrol t hRange
  have hLog := log_two_div_sq_le ht0
  have hMajor : ‖unadjustedMixedRestReading A c t - mixedAdjustmentIsolatedLinear A c t‖ ≤
      mixedAngularNormFactor * (W * (Real.exp (E t) - 1)) := by
    unfold mixedAngularNormFactor
    apply Lp.norm_le_of_ae_bound (mul_nonneg hW (sub_nonneg.mpr (Real.one_le_exp hE0)))
    filter_upwards [Lp.coeFn_sub (unadjustedMixedRestReading A c t) (mixedAdjustmentIsolatedLinear A c t),
      coe_unadjustedMixedRestReading A c ht0, coe_mixedAdjustmentIsolatedLinear A c t] with z hz h₁ h₂
    rw [hz, Pi.sub_apply, h₁, h₂]
    unfold unadjustedPoint
    rw [← smul_sub, ← mul_sub]
    change ‖t.val⁻¹ • (physicalMixedDeflectionWeight z *
      angularBornRemainder (orderedSG c A t) z.1.1 z.2.1 z.1.2 z.2.2)‖ ≤ _
    rw [norm_smul, norm_mul, physicalMixedDeflectionWeight, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr ht0.le),
      Real.norm_of_nonneg (angularWeight_bounds z.1.1 z.2.1).1]
    have hRem := angularBornRemainder_weight_le hR (by positivity [ht0]) (mul_nonneg hW ht0.le)
      z.1.1 z.2.1 z.1.2 z.2.2
    change _ ≤ W * t.val * (Real.exp (E t) - 1) at hRem
    exact (mul_le_mul_of_nonneg_left hRem (inv_nonneg.mpr ht0.le)).trans_eq (by field_simp [ht0.ne'])
  rw [mixedAdjustmentIsolated_zero_eq]
  refine hMajor.trans ?_
  calc
    _ ≤ mixedAngularNormFactor * (W * (2 * E t)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp hW) mixedAngularNormFactor_nonneg
    _ = (mixedAngularNormFactor * W * (2*36*S)) * t.val * (1 + Real.log (2/t.val)^2) := by
      dsimp [E]
      ring
    _ ≤ C * t.val * (1 + |Real.log t.val|)^2 := by
      dsimp [C]
      rw [show (mixedAngularNormFactor * W * (2*36*S) * (1 + |Real.log 2|)^2) *
        t.val * (1 + |Real.log t.val|)^2 = (mixedAngularNormFactor * W * (2*36*S)) *
        t.val * ((1 + |Real.log 2|)^2 * (1 + |Real.log t.val|)^2) by ring]
      exact mul_le_mul_of_nonneg_left hLog (by positivity)

/-- The fixed-profile equation has cubic logarithmic size if the physical
correction has quadratic size and admits a real frozen crossing up to a
cubic remainder. The isolated linear approximation may use the actual
zero-profile kernel at each mass. Only its size of error and its real
orthogonality to the frozen crossing enter here. -/
theorem mixedAdjustmentProfile_cubic_of_frozen_crossing
    (A : CollisionData) (c : Constants) {T : ℝ} (G : MixedAdjustmentGroups c T)
    (r : MixedAdjustmentTrial T)
    (heq : ∀ t, mixedAdjustmentIsolatedDefect A c r t + mixedAdjustmentCoupledDefect A c G r t = 0)
    (lead frozen : PositiveMassParameter → MixedReadout)
    {δ H : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H) (b : ℕ)
    (hCorrection : ∀ t : PositiveMassParameter, t.val < δ →
      ‖mixedAdjustmentCorrection A c G r t‖ ≤ H * t.val^2 * (1 + |Real.log t.val|)^b)
    (hF : ∀ t : PositiveMassParameter, t.val < δ →
      ‖mixedAdjustmentIsolated A c (0 : MixedAdjustmentTrial T) t - lead t‖ ≤
        H * t.val * (1 + |Real.log t.val|)^b)
    (hE : ∀ t : PositiveMassParameter, t.val < δ →
      ‖mixedAdjustmentCorrection A c G r t - frozen t‖ ≤
        H * t.val^3 * (1 + |Real.log t.val|)^b)
    (hOrthogonal : ∀ t : PositiveMassParameter, t.val < δ → (⟪lead t,frozen t⟫_ℂ).re = 0) :
    ∃ p B : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |mixedAdjustmentProfile r t| ≤ B * t^3 * (1 + |Real.log t|)^p := by
  let κ := physicalMixedAdjustmentSlope A
  have hκ : 0 < κ := physicalMixedAdjustmentSlope_pos A
  obtain ⟨e, he, B, C, hB, hC, hIso⟩ := exists_isolatedMixedUniform A c
  obtain ⟨d, hd, hSecant⟩ := mixedAdjustmentIsolatedDefect_born_secant_small A c
    (show 0 < κ/4 by positivity)
  have hBD : dist r 0 ≤ 1 := by
    change dist r.val 0 ≤ 1
    rw [dist_zero_right]
    exact r.property.1
  let D := 2 * (C*H + B*H + 2*H^2) + H^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨((2*b : ℕ) : ℝ), D / (3*κ/4), ?_⟩
  have hε : 0 < min δ (min e (min d 1)) := lt_min hδ (lt_min he (lt_min hd zero_lt_one))
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  have htδ : t < δ := ht.2.trans_le (min_le_left ..)
  have hte' : t < min e (min d 1) := ht.2.trans_le (min_le_right ..)
  have hte : t < e := hte'.trans_le (min_le_left ..)
  have htd' : t < min d 1 := hte'.trans_le (min_le_right ..)
  have htd : t < d := htd'.trans_le (min_le_left ..)
  have ht1 : t ≤ 1 := (htd'.trans_le (min_le_right ..)).le
  let q : PositiveMassParameter := ⟨t, ht.1⟩
  let L := (1 + |Real.log t|)^b
  let v := mixedAdjustmentIsolated A c (0 : MixedAdjustmentTrial T) q
  let x := mixedAdjustmentIsolated A c r q
  let y := mixedAdjustmentCorrection A c G r q
  have hL : 1 ≤ L := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg (Real.log t)))
  have ht0 : 0 ≤ t := ht.1.le
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hLsq : L ≤ L^2 := by nlinarith
  have ht3 : t^3 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
  have ht4 : t^4 ≤ t^3 := by nlinarith [mul_nonneg (pow_nonneg ht.1.le 3) (sub_nonneg.mpr ht1)]
  have hy : ‖y‖ ≤ H * t^2 * L := hCorrection q htδ
  have hv : ‖v‖ ≤ B := (hIso q hte 0 r).1
  have hxv : ‖x-v‖ ≤ C*t := by
    refine (hIso q hte r 0).2.trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine (mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) hBD).trans ?_
    exact Real.rpow_le_self_of_le_one ht.1.le ht1 (by norm_num)
  have hFrozen : ‖frozen q‖ ≤ 2 * H * t^2 * L := by
    refine (norm_le_norm_sub_add (frozen q) y).trans ?_
    rw [norm_sub_rev]
    calc
      _ ≤ H*t^3*L + H*t^2*L := add_le_add (hE q htδ) hy
      _ ≤ H*t^2*L + H*t^2*L := by gcongr
      _ = _ := by ring
  have hExpansion : (⟪x,y⟫_ℂ).re = (⟪x-v,y⟫_ℂ).re + (⟪v,y-frozen q⟫_ℂ).re +
      (⟪v-lead q,frozen q⟫_ℂ).re := by
    simp only [inner_sub_left, inner_sub_right, Complex.sub_re, hOrthogonal q htδ]
    ring
  have hPair : |(⟪x,y⟫_ℂ).re| ≤ (C*H + B*H + 2*H^2)*t^3*L^2 := by
    have h₁ := (abs_re_inner_le (x-v) y).trans
      (mul_le_mul hxv hy (norm_nonneg _) (by positivity))
    have h₂ := (abs_re_inner_le v (y-frozen q)).trans
      (mul_le_mul hv (hE q htδ) (norm_nonneg _) hB)
    have h₃ := (abs_re_inner_le (v-lead q) (frozen q)).trans
      (mul_le_mul (hF q htδ) hFrozen (norm_nonneg _) (by positivity))
    rw [hExpansion]
    calc
      _ ≤ (|(⟪x-v,y⟫_ℂ).re| + |(⟪v,y-frozen q⟫_ℂ).re|) +
          |(⟪v-lead q,frozen q⟫_ℂ).re| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (C*t*(H*t^2*L) + B*(H*t^3*L)) + (H*t*L)*(2*H*t^2*L) :=
        add_le_add (add_le_add h₁ h₂) h₃
      _ ≤ (C*t*(H*t^2*L^2) + B*(H*t^3*L^2)) + (H*t*L)*(2*H*t^2*L) := by gcongr
      _ = _ := by ring
  have hCoupled : |mixedAdjustmentCoupledDefect A c G r q| ≤ D*t^3*L^2 := by
    change |‖x+y‖^2 - ‖x‖^2| ≤ _
    rw [norm_add_sq (𝕜 := ℂ)]
    change |‖x‖^2 + 2*(⟪x,y⟫_ℂ).re + ‖y‖^2 - ‖x‖^2| ≤ _
    rw [show ‖x‖^2 + 2*(⟪x,y⟫_ℂ).re + ‖y‖^2 - ‖x‖^2 =
      2*(⟪x,y⟫_ℂ).re + ‖y‖^2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (sq_nonneg ‖y‖)]
    have hy2 : ‖y‖^2 ≤ H^2*t^3*L^2 := calc
      _ ≤ (H*t^2*L)^2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      _ = H^2*t^4*L^2 := by ring
      _ ≤ H^2*t^3*L^2 := by gcongr
    exact (add_le_add (mul_le_mul_of_nonneg_left hPair (by norm_num)) hy2).trans_eq (by dsimp [D]; ring)
  have hI0 := mixedAdjustmentIsolatedDefect_zero_of_profile_zero A c 0 q (profile_zero T q)
  have hLocal := hSecant q htd r 0
  dsimp only at hLocal
  rw [mixedRestBorn_pairing_eq_slope, hI0, profile_zero, sub_zero, sub_zero] at hLocal
  have hMatch : mixedAdjustmentIsolatedDefect A c r q = -mixedAdjustmentCoupledDefect A c G r q :=
    eq_neg_of_add_eq_zero_left (heq q)
  have hAbsorb : (3*κ/4)*|mixedAdjustmentProfile r q| ≤ D*t^3*L^2 := by
    let a := mixedAdjustmentProfile r q
    let z := mixedAdjustmentCoupledDefect A c G r q
    change |mixedAdjustmentIsolatedDefect A c r q - κ*a| ≤ (κ/4)*|a| at hLocal
    rw [hMatch] at hLocal
    change |-z - κ*a| ≤ _ at hLocal
    have h := abs_add_le (-z - κ*a) z
    rw [show -z - κ*a + z = -(κ*a) by ring, abs_neg, abs_mul, abs_of_pos hκ] at h
    change |z| ≤ D*t^3*L^2 at hCoupled
    change (3*κ/4)*|a| ≤ _
    linarith
  have hden : 0 < 3*κ/4 := by positivity
  rw [Nat.mul_comm 2 b, Real.rpow_natCast, pow_mul]
  change |mixedAdjustmentProfile r q| ≤ D / (3*κ/4) * t^3 * L^2
  rw [show D / (3*κ/4) * t^3 * L^2 = (D*t^3*L^2) / (3*κ/4) by ring]
  exact (le_div_iff₀ hden).mpr (by rwa [mul_comm])

end QG.Scalar.Scattering
