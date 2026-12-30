import QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionKernel
import QG.Scalar.Scattering.Collision.Mixed.MixedTree

/-! Uniform integrability and mass of the canonical trial deflections. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem trialNorm_slice_integrable (c : Constants) (A : CollisionData) {t : ℝ}
    (ht : 0 < t) (i j : Hel) {f : Angle → Angle × Angle} (hf : Measurable f) :
    Integrable (fun n => ‖orderedSG c A t (f n).1 (f n).2 i j‖) phaseTwo := by
  obtain ⟨R, hR⟩ := orderedSG_bound c A t ht
  exact Integrable.of_bound (((measurable_ordered_fibre c A t i j).comp hf).norm.aestronglyMeasurable)
    R (Eventually.of_forall fun n => by rw [norm_norm]; exact hR _ _ _ _)

private theorem trialDeflection_measurable (c : Constants) (A : CollisionData) (r : ChargeTrial) :
    Measurable (trialDeflection c A r) := measurable_ordered_deflection c (withTrialCharge A r)

theorem trialDeflection_nonneg (c : Constants) (A : CollisionData) (r : ChargeTrial) (t : ℝ) :
    0 ≤ trialDeflection c A r t := deflection_nonneg _ _

/-- Uniform row, column and weighted entry bounds in the infrared. -/
theorem orderedTrialKernel_bounds_small (c : Constants) (A : CollisionData) :
    ∃ e > (0 : ℝ), ∃ S W : ℝ, 0 ≤ S ∧ 0 ≤ W ∧
      ∀ t ∈ Ioc (0 : ℝ) e, ∀ r : ChargeTrial,
        (∀ v i j, (∫ u, ‖orderedSG c (withTrialCharge A r) t v u i j‖ ∂phaseTwo) ≤ S) ∧
        (∀ u i j, (∫ v, ‖orderedSG c (withTrialCharge A r) t v u i j‖ ∂phaseTwo) ≤ S) ∧
        ∀ v u i j, (1 - ⟪v.val,u.val⟫_ℝ) * ‖orderedSG c (withTrialCharge A r) t v u i j‖ ≤ W * t := by
  obtain ⟨a, ha, S, hS, hs⟩ := orderedSG_integral_bounds_small c (withTrialCharge A envelopeChargeTrial)
  obtain ⟨C, hC, htree⟩ := ordered_tree_forward_weight_bound c
  let e := min a (A.edge / 2)
  have he : 0 < e := lt_min ha (half_pos A.small.2.1)
  refine ⟨e, he, S, c.mass ^ 2 * C, hS, by positivity, ?_⟩
  intro t ht r
  have hta : t ∈ Ioc 0 a := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have htE : t ≤ A.edge / 2 := ht.2.trans (min_le_right _ _)
  have h := hs t hta
  have hd (v u : Angle) (i j : Hel) :
      ‖orderedSG c (withTrialCharge A r) t v u i j‖ ≤
        ‖orderedSG c (withTrialCharge A envelopeChargeTrial) t v u i j‖ :=
    (orderedSG_trial_norm_le c A r ht.1 v u i j).trans_eq (trialMixedEnvelope_small_eq c A ht.1 htE v u i j)
  refine ⟨?_, ?_, ?_⟩
  · intro v i j
    exact (integral_mono
      (trialNorm_slice_integrable c (withTrialCharge A r) ht.1 i j (measurable_const.prodMk measurable_id))
      (trialNorm_slice_integrable c (withTrialCharge A envelopeChargeTrial) ht.1 i j
        (measurable_const.prodMk measurable_id)) (fun u => hd v u i j)).trans (h.1 v i j)
  · intro u i j
    exact (integral_mono
      (trialNorm_slice_integrable c (withTrialCharge A r) ht.1 i j (measurable_id.prodMk measurable_const))
      (trialNorm_slice_integrable c (withTrialCharge A envelopeChargeTrial) ht.1 i j
        (measurable_id.prodMk measurable_const)) (fun v => hd v u i j)).trans (h.2 u i j)
  · intro v u i j
    have hw : 0 ≤ 1 - ⟪v.val,u.val⟫_ℝ := sub_nonneg.mpr (abs_le.mp (angle_fraction v u).1).2
    have hm : 0 < c.mass * Real.sqrt t := mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht.1)
    calc
      _ ≤ (1 - ⟪v.val,u.val⟫_ℝ) *
          (trialMixedTreeNorm c t v u i j * trialMixedWeightEnvelope A t ⟪u.val,v.val⟫_ℝ) :=
        mul_le_mul_of_nonneg_left (orderedSG_trial_norm_le c A r ht.1 v u i j) hw
      _ ≤ (1 - ⟪v.val,u.val⟫_ℝ) * trialMixedTreeNorm c t v u i j :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) <|
          trialMixedWeightEnvelope_small_le A ht.1 (angle_fraction u v).1 htE) hw
      _ ≤ (c.mass * Real.sqrt t) ^ 2 * C := htree _ hm u v i j
      _ = _ := by rw [mul_pow, Real.sq_sqrt ht.1.le]; ring

/-- A single constant bounds all trial deflections near zero and a single
inverse-square envelope bounds them away from zero. -/
theorem trialDeflection_uniform_envelope (c : Constants) (A : CollisionData) :
    ∃ e > (0 : ℝ), ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧
      (∀ r, ∀ t ∈ Ioc 0 e, trialDeflection c A r t ≤ P) ∧
      ∀ r, ∀ t ≥ e, trialDeflection c A r t ≤ Q / t ^ 2 := by
  obtain ⟨e, he, S, W, hS, hW, hs⟩ := orderedTrialKernel_bounds_small c A
  obtain ⟨B, hB, hb⟩ := trialMixedEnvelope_bound_away_zero c A e he
  let P := 81 * (W * Real.exp (36 * S)) ^ 2 * phaseTwo.real univ ^ 2
  let M := B * Real.exp (9 * phaseTwo.real univ * B)
  let Q := 81 * (2 * M) ^ 2 * phaseTwo.real univ ^ 2
  refine ⟨e, he, P, Q, by positivity, by positivity, ?_, ?_⟩
  · intro r t ht
    obtain ⟨hrow, hcol, hw⟩ := hs t ht r
    obtain ⟨R, hR⟩ := orderedSG_bound c (withTrialCharge A r) t ht.1
    have hweight (v u : Angle) (i j : Hel) :
        (1 - ⟪v.val,u.val⟫_ℝ) * ‖orderedExponential c (withTrialCharge A r) t v u i j‖ ≤
          (W * t) * Real.exp (36 * S) :=
      angularSeries_weighted_le (measurable_ordered_fibre c (withTrialCharge A r) t)
        hR hS (mul_nonneg hW ht.1.le) hrow hcol hw v u i j
    change deflection (orderedExponential c (withTrialCharge A r) t) t ≤ P
    refine (deflection_le_weighted_bound _ _ hweight).trans_eq ?_
    dsimp only [P]
    field_simp [ht.1.ne']
  · intro r t ht
    have ht₀ : 0 < t := he.trans_le ht
    have hB' (v u : Angle) (i j : Hel) : ‖orderedSG c (withTrialCharge A r) t v u i j‖ ≤ B :=
      (orderedSG_trial_norm_le c A r ht₀ v u i j).trans (hb t ht v u i j)
    change deflection (orderedExponential c (withTrialCharge A r) t) t ≤ Q / t ^ 2
    rw [div_eq_inv_mul]
    refine deflection_le_weighted_bound _ _ fun v u i j => ?_
    have hw : 1 - ⟪v.val,u.val⟫_ℝ ≤ 2 := by linarith [(abs_le.mp (angle_fraction v u).1).1]
    exact mul_le_mul hw (norm_angularSeries_le hB' v u i j) (norm_nonneg _) (by norm_num)

private theorem trial_Ioc_union_Ioi {e : ℝ} (he : 0 < e) : Ioc 0 e ∪ Ioi e = Ioi 0 := by
  ext t
  simp only [mem_union, mem_Ioc, mem_Ioi]
  exact ⟨fun h => h.elim And.left he.trans, fun ht =>
    (le_or_gt t e).imp (fun h => ⟨ht, h⟩) id⟩

/-- The mass and integrability prerequisites of the conditional ordered
charge fixed point hold uniformly over the entire normalized trial set. -/
theorem trialDeflection_uniform_mass (c : Constants) (A : CollisionData) :
    ∃ B : ℝ≥0, ∀ r : ChargeTrial, IntegrableOn (trialDeflection c A r) (Ioi 0) ∧
      (∫ t in Ioi 0, trialDeflection c A r t) ≤ B := by
  obtain ⟨e, he, P, Q, hP, hQ, hl, hh⟩ := trialDeflection_uniform_envelope c A
  let mass : ℝ := P * e + Q * e⁻¹
  refine ⟨⟨mass, by dsimp [mass]; positivity⟩, ?_⟩
  intro r
  let f := trialDeflection c A r
  have hfl : IntegrableOn f (Ioc 0 e) := by
    refine Integrable.of_bound (trialDeflection_measurable c A r).aestronglyMeasurable P ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (trialDeflection_nonneg c A r t)]
    exact hl r t ht
  have htail : IntegrableOn (fun t : ℝ => Q * t ^ (-2 : ℝ)) (Ioi e) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) he).const_mul Q
  have hpow (t : ℝ) (ht : t ∈ Ioi e) : Q * t ^ (-2 : ℝ) = Q / t ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) from rfl, Real.rpow_neg (he.trans ht).le,
      Real.rpow_natCast, div_eq_mul_inv]
  have hfh : IntegrableOn f (Ioi e) := by
    refine htail.mono' (trialDeflection_measurable c A r).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (trialDeflection_nonneg c A r t), hpow t ht]
    exact hh r t ht.le
  rw [← trial_Ioc_union_Ioi he]
  refine ⟨hfl.union hfh, ?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hfl hfh]
  have hm₀ : (∫ _t in Ioc 0 e, P) = P * e := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left he.le, mul_comm]
  have hm₁ : (∫ t in Ioi e, Q * t ^ (-2 : ℝ)) = Q * e⁻¹ := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) he]
    congr 1
    have h : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [h, Real.rpow_neg_one]
    ring
  change (∫ t in Ioc 0 e, f t) + (∫ t in Ioi e, f t) ≤ mass
  rw [show mass = _ + _ from congrArg₂ (· + ·) hm₀.symm hm₁.symm]
  exact add_le_add
    (setIntegral_mono_on hfl (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => hl r t ht)
    (setIntegral_mono_on hfh htail measurableSet_Ioi fun t ht => (hh r t ht.le).trans_eq (hpow t ht).symm)


end QG.Scalar.Scattering
