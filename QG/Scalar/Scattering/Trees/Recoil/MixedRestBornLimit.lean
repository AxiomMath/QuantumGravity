import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornSecant
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCharge

/-! Convergence of the normalized unadjusted physical reading to the
weighted unit-rest Born kernel. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre physicalRestCentre_massParameter from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private weightedAngularColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
open private norm_sq_L2_eq_integral from QG.Scalar.Scattering.Collision.Angular.MixedDeflectionLimit
open private ae_mixedPairFraction_pos from QG.Scalar.Scattering.Collision.Mixed.MixedBoostedKernel
open private mixedRestBorn_bound abs_mixedAdjustmentProfile_le_weight from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2

private abbrev Readout := Lp ℂ 2 (angularPhase.prod angularPhase)

private def unadjustedPoint (A : CollisionData) (c : Constants) (t : ℝ)
    (z : AngularIndex × AngularIndex) : ℂ :=
  t⁻¹ • (physicalMixedDeflectionWeight z *
    angularSeries (orderedSG c A t) z.1.1 z.2.1 z.1.2 z.2.2)

private def bornPoint (c : Constants) (z : AngularIndex × AngularIndex) : ℂ :=
  physicalMixedDeflectionWeight z * (Complex.I * mixedRestBornKernel c z.1.1 z.2.1 z.1.2 z.2.2)

/-- The normalized zero-profile diagonal on the positive mass parameter,
extended by zero at nonpositive arguments. -/
def unadjustedMixedRestReading (A : CollisionData) (c : Constants) (t : ℝ) : Readout :=
  if ht : 0 < t then mixedAdjustmentIsolated A c (0 : MixedAdjustmentTrial 1) ⟨t, ht⟩ else 0

private theorem profile_zero (T : ℝ) (t : PositiveMassParameter) :
    mixedAdjustmentProfile (0 : MixedAdjustmentTrial T) t = 0 := by
  rw [mixedAdjustmentProfile_pos]
  exact mul_zero _

private theorem trialMixedRestAngularKernel_zero (A : CollisionData) (c : Constants)
    (T : ℝ) (t : PositiveMassParameter) :
    trialMixedRestAngularKernel A c (mixedAdjustmentProfile (0 : MixedAdjustmentTrial T))
      (physicalRestCentre c t) = orderedSG c A t := by
  funext v u i j
  rw [show trialMixedRestAngularKernel A c _
    (physicalRestCentre c t) v u i j = _ from
    trialMixedRestAngularKernel_restCentre_apply A c _ t.property v u i j]
  rw [profile_zero, mul_zero, zero_smul, add_zero]

private theorem coe_unadjustedMixedRestReading (A : CollisionData) (c : Constants) {t : ℝ} (ht : 0 < t) :
    ⇑(unadjustedMixedRestReading A c t) =ᵐ[angularPhase.prod angularPhase] unadjustedPoint A c t := by
  unfold unadjustedMixedRestReading
  rw [dite_eq_left ht]
  have h := coe_mixedAdjustmentIsolated A c (0 : MixedAdjustmentTrial 1) ⟨t, ht⟩
  change _ =ᵐ[angularPhase.prod angularPhase] (fun z =>
    t⁻¹ • (physicalMixedDeflectionWeight z *
      angularSeries (trialMixedRestAngularKernel A c
        (mixedAdjustmentProfile (0 : MixedAdjustmentTrial 1)) (physicalRestCentre c ⟨t, ht⟩))
        z.1.1 z.2.1 z.1.2 z.2.2)) at h
  rw [trialMixedRestAngularKernel_zero] at h
  exact h

private theorem orderedSG_control_small (A : CollisionData) (c : Constants) :
    ∃ e > (0 : ℝ), ∃ S W : ℝ, 0 ≤ S ∧ 0 ≤ W ∧
      ∀ t ∈ Ioc (0 : ℝ) e, ∃ R : ℝ,
        AngularEntryControl (orderedSG c A t) R (S * (t * (1 + Real.log (2/t)^2))) (W*t) := by
  obtain ⟨e, he, S, W, hS, hW, h⟩ := mixedAdjustmentAngularControl_small A c
  refine ⟨e, he.1, S, W, hS, hW, fun t ht => ?_⟩
  obtain ⟨R, hR⟩ := h ⟨t, ht.1⟩ ht.2
  refine ⟨R, ?_⟩
  simpa only [trialMixedRestAngularKernel_zero] using
    (hR (0 : MixedAdjustmentTrial 1) 0).1

private theorem normalized_linear_eq (A : CollisionData) (c : Constants)
    {t : ℝ} (ht : 0 < t) (z : AngularIndex × AngularIndex) :
    t⁻¹ • (physicalMixedDeflectionWeight z *
      (Complex.I * orderedSG c A t z.1.1 z.2.1 z.1.2 z.2.2)) =
      (pairChargeMultiplier A t ⟪z.2.1.val, z.1.1.val⟫_ℝ : ℂ) * bornPoint c z := by
  rw [orderedSG_reduction c A t ht, mixedRestTree_eq_massParameter_smul c ht]
  let q := pairChargeMultiplier A t ⟪z.2.1.val, z.1.1.val⟫_ℝ
  let B := mixedRestBornKernel c z.1.1 z.2.1 z.1.2 z.2.2
  let w := physicalMixedDeflectionWeight z
  change t⁻¹ • (w * (Complex.I * ((t • B) * (q : ℂ)))) = (q : ℂ) * (w * (Complex.I * B))
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [Complex.real_smul, Complex.ofReal_inv]
  field_simp [htC]

private theorem norm_bornPoint_le (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ z, ‖bornPoint c z‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := mixedRestBorn_bound c
  refine ⟨C, hC, fun z => ?_⟩
  rw [bornPoint, physicalMixedDeflectionWeight, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (angularWeight_bounds z.1.1 z.2.1).1, norm_mul, Complex.norm_I, one_mul]
  exact h _ _ _ _

private theorem ae_pairFraction_prod_angular :
    ∀ᵐ z : AngularIndex × AngularIndex ∂angularPhase.prod angularPhase,
      0 < pairFraction z.2.1 z.1.1 := by
  have hSet : MeasurableSet {z : AngularIndex × AngularIndex | 0 < pairFraction z.2.1 z.1.1} := by
    apply measurableSet_lt measurable_const
    unfold pairFraction
    fun_prop
  apply (Measure.ae_prod_iff_ae_ae hSet).mpr
  refine ae_of_all _ fun a => ?_
  have h : ∀ᵐ b : Angle ∂phaseTwo, 0 < pairFraction b a.1 :=
    (ae_mixedPairFraction_pos a.1).mono fun b hb => pairFraction_comm a.1 b ▸ hb
  change ∀ᵐ n : Angle × Hel ∂phaseTwo.prod Measure.count, 0 < pairFraction n.1 a.1
  exact (Measure.quasiMeasurePreserving_fst (μ := phaseTwo) (ν := (Measure.count : Measure Hel))).ae h

private theorem cosine_interior_of_pairFraction {a b : Angle} (h : 0 < pairFraction a b) :
    ⟪a.val, b.val⟫_ℝ ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (angle_fraction a b).1
  constructor
  · apply lt_of_le_of_ne hl
    intro he
    simp [pairFraction, ← he] at h
  · apply lt_of_le_of_ne hu
    intro he
    simp [pairFraction, he] at h

private theorem unadjustedPoint_tendsto (A : CollisionData) (c : Constants)
    (z : AngularIndex × AngularIndex) (hz : 0 < pairFraction z.2.1 z.1.1) :
    Tendsto (fun t => unadjustedPoint A c t z) (𝓝[>] (0 : ℝ)) (𝓝 (bornPoint c z)) := by
  obtain ⟨e, he, S, W, hS, hW, hcontrol⟩ := orderedSG_control_small A c
  let R (t : ℝ) := t⁻¹ • (physicalMixedDeflectionWeight z *
    angularBornRemainder (orderedSG c A t) z.1.1 z.2.1 z.1.2 z.2.2)
  let Q (t : ℝ) := (pairChargeMultiplier A t ⟪z.2.1.val, z.1.1.val⟫_ℝ : ℂ) * bornPoint c z
  have hQ : Tendsto Q (𝓝[>] 0) (𝓝 (bornPoint c z)) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pairChargeMultiplier_one A (cosine_interior_of_pairFraction hz))
    simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using h.mul_const (bornPoint c z)
  have hR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hmajor : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ‖R t‖ ≤ W * (Real.exp (36 * (S * (t * (1 + Real.log (2/t)^2)))) - 1) := by
      filter_upwards [Ioc_mem_nhdsGT he] with t ht
      obtain ⟨R₀, h⟩ := hcontrol t ht
      have hm := angularBornRemainder_weight_le h (by positivity [ht.1])
        (mul_nonneg hW ht.1.le) z.1.1 z.2.1 z.1.2 z.2.2
      dsimp only [R]
      rw [norm_smul, norm_mul, physicalMixedDeflectionWeight, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le),
        Real.norm_of_nonneg (angularWeight_bounds z.1.1 z.2.1).1]
      have hf := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr ht.1.le)
      refine hf.trans_eq ?_
      field_simp [ht.1.ne']
    have hex := (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_mixedSchurScale_zero.const_mul S).const_mul 36)).sub_const 1
    have hlim : Tendsto (fun t : ℝ => W * (Real.exp (36 * (S * (t * (1 + Real.log (2/t)^2)))) - 1))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, Real.exp_zero, sub_self, Function.comp_def] using hex.const_mul W
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hmajor hlim
  have hsum := hQ.add hR
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [show Q t = t⁻¹ • (physicalMixedDeflectionWeight z *
    (Complex.I * orderedSG c A t z.1.1 z.2.1 z.1.2 z.2.2)) from (normalized_linear_eq A c ht z).symm]
  dsimp only [R, unadjustedPoint, angularBornRemainder]
  simp only [Complex.real_smul]
  ring

private theorem unadjustedPoint_bounded (A : CollisionData) (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z, ‖unadjustedPoint A c t z‖ ≤ C := by
  obtain ⟨e, he, S, W, hS, hW, hcontrol⟩ := orderedSG_control_small A c
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 36 * (S * (t * (1 + Real.log (2/t)^2))) ≤ 1 :=
    (((tendsto_mixedSchurScale_zero.const_mul S).const_mul 36).eventually
      (Iic_mem_nhds (by simpa only [mul_zero] using (zero_lt_one : (0 : ℝ) < 1))))
  refine ⟨W * Real.exp 1, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT he, hsmall] with t ht hsmall z
  obtain ⟨R, h⟩ := hcontrol t ht
  have hw := angularSeries_weighted_le h.meas h.entry (by positivity [ht.1])
    (mul_nonneg hW ht.1.le) h.row h.col h.weight z.1.1 z.2.1 z.1.2 z.2.2
  unfold unadjustedPoint
  rw [norm_smul, norm_mul, physicalMixedDeflectionWeight, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le),
    Real.norm_of_nonneg (angularWeight_bounds z.1.1 z.2.1).1]
  calc
    _ ≤ t⁻¹ * (W*t * Real.exp (36 * (S * (t * (1 + Real.log (2/t)^2))))) :=
      mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr ht.1.le)
    _ = W * Real.exp (36 * (S * (t * (1 + Real.log (2/t)^2)))) := by field_simp [ht.1.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsmall) hW

/-- The physical zero-profile reading has the isolated Born limit in the
same weighted Hilbert space as the coupled reading. -/
theorem tendsto_unadjustedMixedRestReading_born (A : CollisionData) (c : Constants) :
    Tendsto (unadjustedMixedRestReading A c) (𝓝[>] (0 : ℝ)) (𝓝 (mixedRestBornBase c)) := by
  obtain ⟨C, hC, hCbound⟩ := unadjustedPoint_bounded A c
  obtain ⟨B, hB, hBbound⟩ := norm_bornPoint_le c
  let μ := angularPhase.prod angularPhase
  let f (t : ℝ) (z : AngularIndex × AngularIndex) := ‖unadjustedPoint A c t z - bornPoint c z‖ ^ 2
  have hcoe (t : ℝ) (ht : 0 < t) :
      (fun z => ‖(unadjustedMixedRestReading A c t - mixedRestBornBase c) z‖ ^ 2) =ᵐ[μ] f t := by
    filter_upwards [Lp.coeFn_sub (unadjustedMixedRestReading A c t) (mixedRestBornBase c),
      coe_unadjustedMixedRestReading A c ht, coe_mixedRestBornBase c] with z hz h₁ h₂
    rw [hz, Pi.sub_apply, h₁, h₂]
    rfl
  have hlim : Tendsto (fun t => ∫ z, f t z ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    suffices h : Tendsto (fun t => ∫ z, f t z ∂μ) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ _ : AngularIndex × AngularIndex, (0 : ℝ) ∂μ)) by
      simpa only [integral_zero] using h
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (C+B)^2)
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact ((Lp.aestronglyMeasurable (_ - mixedRestBornBase c)).norm.pow 2).congr (hcoe t ht)
    · filter_upwards [hCbound] with t ht
      exact ae_of_all _ fun z => by
        rw [show ‖f t z‖ = f t z from Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (ht z) (hBbound z))) 2
    · exact integrable_const _
    · filter_upwards [ae_pairFraction_prod_angular] with z hz
      simpa only [f, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        ((unadjustedPoint_tendsto A c z hz).sub (tendsto_const_nhds (x := bornPoint c z))).norm.pow 2
  have hsq : Tendsto (fun t => ‖unadjustedMixedRestReading A c t - mixedRestBornBase c‖^2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hlim.congr' (eventually_mem_nhdsWithin.mono fun t ht => by
        change (∫ z, f t z ∂μ) = ‖unadjustedMixedRestReading A c t - mixedRestBornBase c‖ ^ 2
        rw [norm_sq_L2_eq_integral, integral_congr_ae (hcoe t ht)])
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hroot

private theorem mixedAdjustmentIsolated_zero_eq (A : CollisionData) (c : Constants) (T : ℝ)
    (t : PositiveMassParameter) :
    mixedAdjustmentIsolated A c (0 : MixedAdjustmentTrial T) t =
      unadjustedMixedRestReading A c t := by
  have ht : 0 < t.val := t.property
  rw [unadjustedMixedRestReading, dite_eq_left ht]
  unfold mixedAdjustmentIsolated
  apply fixedTotalIsolatedMixedDeflection_congr_at_mass
  rw [physicalRestCentre_massParameter, profile_zero, profile_zero]

/-- The isolated squared deflection has its Born secant uniformly over all
trial ceilings and profiles. The norm and inner product use the original
product of rest phase space and the two Cartesian spin counts. -/
theorem mixedAdjustmentIsolatedDefect_born_secant_small
    (A : CollisionData) (c : Constants) {ε : ℝ} (hε : 0 < ε) :
    ∃ e > (0 : ℝ), ∀ t : PositiveMassParameter, t.val < e →
      ∀ {T : ℝ} (r s : MixedAdjustmentTrial T),
        let d := mixedAdjustmentProfile r t - mixedAdjustmentProfile s t
        |mixedAdjustmentIsolatedDefect A c r t - mixedAdjustmentIsolatedDefect A c s t -
          (2 * (⟪mixedRestBornBase c, mixedRestBornDirection A c⟫_ℂ).re) * d| ≤ ε * |d| := by
  obtain ⟨a, ha, S, W, hS, hW, hcontrol⟩ := mixedAdjustmentAngularControl_small A c
  let base := mixedRestBornBase c
  let direction := mixedRestBornDirection A c
  let E (t : ℝ) := (mixedAngularNormFactor * W) *
    (Real.exp (36 * (S * (t * (1 + Real.log (2/t)^2)))) - 1)
  let endpointError (t : ℝ) := ‖unadjustedMixedRestReading A c t - base‖ +
    (E t + ‖direction‖) * t ^ (3/2 : ℝ)
  let D (t : ℝ) := (2 * (‖base‖ + endpointError t)) * E t + (2 * endpointError t) * ‖direction‖
  have hE : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_mixedSchurScale_zero.const_mul S).const_mul 36)).sub_const 1
    simpa only [E, Function.comp_def, mul_zero, Real.exp_zero, sub_self] using
      h.const_mul (mixedAngularNormFactor * W)
  have hU : Tendsto endpointError (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((tendsto_unadjustedMixedRestReading_born A c).sub
      (tendsto_const_nhds (x := base))).norm
    have hp : Tendsto (fun t : ℝ => t ^ (3/2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hp' : Tendsto (fun t : ℝ => t ^ (3/2 : ℝ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (3/2 : ℝ))) :=
        (Real.continuousAt_rpow_const 0 (3/2 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa only [Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0)] using hp'
    simpa only [endpointError, base, sub_self, norm_zero, mul_zero, add_zero] using
      h0.add ((hE.add_const ‖direction‖).mul hp)
  have hD : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have h := (((hU.const_add ‖base‖).const_mul 2).mul hE).add
      ((hU.const_mul 2).mul_const ‖direction‖)
    simpa only [D, mul_zero, zero_mul, add_zero] using h
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ a ∧ D t ≤ ε := by
    filter_upwards [Ioc_mem_nhdsGT ha.1, hD.eventually (Iic_mem_nhds hε)] with t ht hDt
    exact ⟨ht.2, hDt⟩
  obtain ⟨e, he, hle⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ha.1).mp hsmall
  refine ⟨e, he, fun t ht T r s => ?_⟩
  have htpos : 0 < t.val := t.property
  have hta := hle ⟨htpos, ht⟩
  obtain ⟨R, hR⟩ := hcontrol t hta.1
  have hdelta (r s : MixedAdjustmentTrial T) :
      let d := mixedAdjustmentProfile r t - mixedAdjustmentProfile s t
      ‖mixedAdjustmentIsolated A c r t - mixedAdjustmentIsolated A c s t - d • direction‖ ≤
        E t.val * |d| := by
    obtain ⟨hr, hs, hrs⟩ := hR r s
    have hp := norm_mixedAdjustmentIsolated_sub_born_le A c r s t
      (by positivity [htpos]) (mul_nonneg hW htpos.le) hr hs hrs
    refine hp.trans_eq ?_
    dsimp only [E]
    field_simp [htpos.ne']
  have hEpos : 0 ≤ E t.val := by
    dsimp only [E]
    exact mul_nonneg (mul_nonneg mixedAngularNormFactor_nonneg hW)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity [htpos])))
  have hclose (r : MixedAdjustmentTrial T) :
      ‖mixedAdjustmentIsolated A c r t - base‖ ≤ endpointError t.val := by
    let x := mixedAdjustmentIsolated A c r t
    let y := mixedAdjustmentIsolated A c (0 : MixedAdjustmentTrial T) t
    let d := mixedAdjustmentProfile r t
    have hr := hdelta r (0 : MixedAdjustmentTrial T)
    dsimp only at hr
    rw [profile_zero, sub_zero] at hr
    change ‖x - y - d • direction‖ ≤ E t.val * |d| at hr
    have hy : y = unadjustedMixedRestReading A c t.val :=
      mixedAdjustmentIsolated_zero_eq A c T t
    calc
      ‖x - base‖ ≤ ‖x - y‖ + ‖y - base‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖x - y - d • direction‖ + ‖d • direction‖ + ‖y - base‖ := by
        gcongr
        simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub (x - y) (d • direction) 0
      _ ≤ E t.val * |d| + |d| * ‖direction‖ + ‖y - base‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
      _ = ‖y - base‖ + (E t.val + ‖direction‖) * |d| := by ring
      _ ≤ endpointError t.val := by
        change _ ≤ ‖unadjustedMixedRestReading A c t.val - base‖ + _
        rw [← hy]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (abs_mixedAdjustmentProfile_le_weight r t) (add_nonneg hEpos (norm_nonneg _))) _
  let x := mixedAdjustmentIsolated A c r t
  let y := mixedAdjustmentIsolated A c s t
  let d := mixedAdjustmentProfile r t - mixedAdjustmentProfile s t
  have hcancel : mixedAdjustmentIsolatedDefect A c r t - mixedAdjustmentIsolatedDefect A c s t =
      ‖x‖ ^ 2 - ‖y‖ ^ 2 := by unfold mixedAdjustmentIsolatedDefect x y; ring
  dsimp only
  rw [hcancel]
  change |‖x‖ ^ 2 - ‖y‖ ^ 2 - (2 * (⟪base,direction⟫_ℂ).re) * d| ≤ ε * |d|
  refine (norm_sq_secant_le x y base direction d).trans ?_
  have hx : ‖x‖ ≤ ‖base‖ + endpointError t.val :=
    (norm_le_insert' x base).trans (add_le_add_right (hclose r) _)
  have hy : ‖y‖ ≤ ‖base‖ + endpointError t.val :=
    (norm_le_insert' y base).trans (add_le_add_right (hclose s) _)
  have hxy : ‖x‖ + ‖y‖ ≤ 2 * (‖base‖ + endpointError t.val) :=
    (add_le_add hx hy).trans_eq (by ring)
  have hclose' : ‖x - base‖ + ‖y - base‖ ≤ 2 * endpointError t.val :=
    (add_le_add (hclose r) (hclose s)).trans_eq (by ring)
  calc
    _ ≤ (2 * (‖base‖ + endpointError t.val)) * (E t.val * |d|) +
        (2 * endpointError t.val) * (|d| * ‖direction‖) := by
      exact add_le_add (mul_le_mul hxy (hdelta r s) (norm_nonneg _)
        (hxy.trans' (add_nonneg (norm_nonneg _) (norm_nonneg _))))
        (mul_le_mul_of_nonneg_right hclose' (by positivity))
    _ = D t.val * |d| := by unfold D; ring
    _ ≤ ε * |d| := mul_le_mul_of_nonneg_right hta.2 (abs_nonneg _)

/-- The exact integral for the prescribed slope, on the product of the two phase measures
with Cartesian spin counts. -/
theorem mixedRestBorn_pairing_eq_integral (A : CollisionData) (c : Constants) :
    2 * (⟪mixedRestBornBase c, mixedRestBornDirection A c⟫_ℂ).re =
      2 * ∫ z : AngularIndex × AngularIndex,
        A.bump ⟪z.2.1.val, z.1.1.val⟫_ℝ *
          ‖(1 - ⟪z.1.1.val, z.2.1.val⟫_ℝ) •
            mixedRestBornKernel c z.1.1 z.2.1 z.1.2 z.2.2‖ ^ 2
          ∂(angularPhase.prod angularPhase) := by
  rw [L2.inner_def]
  change 2 * RCLike.re (∫ z, ⟪mixedRestBornBase c z, mixedRestBornDirection A c z⟫_ℂ
    ∂(angularPhase.prod angularPhase)) = _
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [coe_mixedRestBornBase c, coe_mixedRestBornDirection A c] with z hb hd
  let x := physicalMixedDeflectionWeight z *
    (Complex.I * mixedRestBornKernel c z.1.1 z.2.1 z.1.2 z.2.2)
  let d := A.bump ⟪z.2.1.val, z.1.1.val⟫_ℝ
  have hd' : mixedRestBornDirection A c z = d • x := by
    rw [hd, mixedRestBumpKernel]
    simp only [x, d, Complex.real_smul]
    ring
  change (⟪mixedRestBornBase c z, mixedRestBornDirection A c z⟫_ℂ).re = _
  rw [show mixedRestBornBase c z = x from hb, hd', ← Complex.coe_smul,
    inner_smul_right, Complex.re_ofReal_mul]
  change d * RCLike.re ⟪x,x⟫_ℂ = _
  rw [← norm_sq_eq_re_inner]
  congr 1
  have hx : x = Complex.I *
      ((1 - ⟪z.1.1.val, z.2.1.val⟫_ℝ) •
        mixedRestBornKernel c z.1.1 z.2.1 z.1.2 z.2.2) := by
    simp only [x, physicalMixedDeflectionWeight, Complex.real_smul]
    ring
  rw [hx, norm_mul, Complex.norm_I, one_mul]

/-- The checked secant supplies the isolated premise of the supported
fixed-point theorem once the Born pairing is identified with the prescribed
slope. -/
theorem mixedAdjustmentIsolatedDefect_secant_of_born_pairing (A : CollisionData) (c : Constants)
    (hborn : 2 * (⟪mixedRestBornBase c, mixedRestBornDirection A c⟫_ℂ).re =
      physicalMixedAdjustmentSlope A) :
    ∃ e > (0 : ℝ), ∀ (T : ℝ), T ≤ e → ∀ (r s : MixedAdjustmentTrial T)
      (t : PositiveMassParameter), t.val < T →
      |mixedAdjustmentIsolatedDefect A c r t - mixedAdjustmentIsolatedDefect A c s t -
        physicalMixedAdjustmentSlope A * (mixedAdjustmentProfile r t - mixedAdjustmentProfile s t)| ≤
        (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 4 * dist r s := by
  have hpos := div_pos (physicalMixedAdjustmentSlope_pos A) (by norm_num : (0 : ℝ) < 4)
  obtain ⟨e, he, h⟩ := mixedAdjustmentIsolatedDefect_born_secant_small A c hpos
  refine ⟨e, he, fun T hT r s t ht => ?_⟩
  have hsec := h t (ht.trans_le hT) r s
  dsimp only at hsec
  rw [hborn] at hsec
  calc
    _ ≤ (physicalMixedAdjustmentSlope A / 4) *
        |mixedAdjustmentProfile r t - mixedAdjustmentProfile s t| := hsec
    _ ≤ (physicalMixedAdjustmentSlope A / 4) * (mixedProfileWeight t * dist r s) := by
      apply mul_le_mul_of_nonneg_left _ hpos.le
      simpa only [mul_comm] using mixedAdjustmentProfile_sub_le r s t
    _ = _ := by ring

end QG.Scalar.Scattering
