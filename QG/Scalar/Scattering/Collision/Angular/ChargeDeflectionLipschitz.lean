import QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionSeries

/-! The uniform Lipschitz constant of the actual trial deflection. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem angleWeight (v u : Angle) :
    0 ≤ 1 - ⟪v.val,u.val⟫_ℝ ∧ 1 - ⟪v.val,u.val⟫_ℝ ≤ 2 := by
  have h := abs_le.mp (angle_fraction v u).1
  constructor <;> linarith [h.1, h.2]

private theorem kernelNorm_integrable {T : AngularKernel} {R : ℝ}
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => T z.1 z.2 i j))
    (hR : ∀ v u i j, ‖T v u i j‖ ≤ R) {f : Angle → Angle × Angle} (hf : Measurable f)
    (i j : Hel) : Integrable (fun a => ‖T (f a).1 (f a).2 i j‖) phaseTwo :=
  Integrable.of_bound ((hm i j).comp hf).norm.aestronglyMeasurable R
    (Eventually.of_forall fun a => by rw [norm_norm]; exact hR _ _ _ _)

private theorem kernelControl_of_entry {T : AngularKernel} {R : ℝ}
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => T z.1 z.2 i j))
    (h : ∀ v u i j, ‖T v u i j‖ ≤ R) :
    AngularEntryControl T R (R * phaseTwo.real univ) (2 * R) := by
  refine ⟨hm, h, ?_, ?_, ?_⟩
  · intro v i j
    calc
      _ ≤ ‖∫ u, ‖T v u i j‖ ∂phaseTwo‖ := le_abs_self _
      _ ≤ _ := norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => by
        simpa only [norm_norm] using h v u i j)
  · intro u i j
    calc
      _ ≤ ‖∫ v, ‖T v u i j‖ ∂phaseTwo‖ := le_abs_self _
      _ ≤ _ := norm_integral_le_of_norm_le_const (Eventually.of_forall fun v => by
        simpa only [norm_norm] using h v u i j)
  · intro v u i j
    exact mul_le_mul (angleWeight v u).2 (h _ _ _ _) (norm_nonneg _) (by norm_num)

private theorem orderedTrial_control_small (c : Constants) (A : CollisionData) :
    ∃ e > (0 : ℝ), ∃ S W : ℝ, 0 ≤ S ∧ 0 ≤ W ∧ ∀ t ∈ Ioc (0 : ℝ) e, ∃ R : ℝ,
      ∀ r s : ChargeTrial,
      let B := orderedSG c (withTrialCharge A r) t
      let D := orderedSG c (withTrialCharge A s) t
      let δ := dist r s
      AngularEntryControl B R S (W*t) ∧ AngularEntryControl D R S (W*t) ∧
        AngularEntryControl (angularSub B D) (R*δ) (S*δ) (W*t*δ) := by
  obtain ⟨a, ha, S, W, hS, hW, hsmall⟩ := orderedTrialKernel_bounds_small c A
  let e := min a (A.edge / 2)
  have he : 0 < e := lt_min ha (half_pos A.small.2.1)
  refine ⟨e, he, S, W, hS, hW, ?_⟩
  intro t ht
  let T := orderedSG c (withTrialCharge A envelopeChargeTrial) t
  have htA : t ∈ Ioc 0 a := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have htE : t ≤ A.edge / 2 := ht.2.trans (min_le_right _ _)
  obtain ⟨R, hR⟩ := orderedSG_bound c (withTrialCharge A envelopeChargeTrial) t ht.1
  have hTmeas := measurable_ordered_fibre c (withTrialCharge A envelopeChargeTrial) t
  refine ⟨R, ?_⟩
  intro r s B D δ
  have hE (v u : Angle) (i j : Hel) :
      trialMixedTreeNorm c t v u i j * trialMixedWeightEnvelope A t ⟪u.val,v.val⟫_ℝ =
        ‖T v u i j‖ := trialMixedEnvelope_small_eq c A ht.1 htE v u i j
  have hentry (k : ChargeTrial) (v u : Angle) (i j : Hel) :
      ‖orderedSG c (withTrialCharge A k) t v u i j‖ ≤ R :=
    ((orderedSG_trial_norm_le c A k ht.1 v u i j).trans_eq (hE v u i j)).trans (hR _ _ _ _)
  have hctrl (k : ChargeTrial) : AngularEntryControl (orderedSG c (withTrialCharge A k) t) R S (W*t) :=
    ⟨measurable_ordered_fibre c (withTrialCharge A k) t, hentry k,
      (hsmall t htA k).1, (hsmall t htA k).2.1, (hsmall t htA k).2.2⟩
  refine ⟨hctrl r, hctrl s, ?_⟩
  have hd (v u : Angle) (i j : Hel) : ‖angularSub B D v u i j‖ ≤ ‖T v u i j‖ * δ := by
    rw [← hE v u i j]
    exact orderedSG_trial_diff_le c A r s ht.1 v u i j
  have hdR (v u : Angle) (i j : Hel) : ‖angularSub B D v u i j‖ ≤ R * δ :=
    (hd v u i j).trans (mul_le_mul_of_nonneg_right (hR _ _ _ _) dist_nonneg)
  have hm (i j : Hel) : Measurable (fun z : Angle × Angle => angularSub B D z.1 z.2 i j) :=
    ((hctrl r).meas i j).sub ((hctrl s).meas i j)
  refine ⟨hm, hdR, ?_, ?_, ?_⟩
  · intro v i j
    calc
      _ ≤ ∫ u, ‖T v u i j‖ * δ ∂phaseTwo := integral_mono
        (kernelNorm_integrable hm hdR (measurable_const.prodMk measurable_id) i j)
        ((kernelNorm_integrable hTmeas hR (measurable_const.prodMk measurable_id) i j).mul_const δ)
        (fun u => hd v u i j)
      _ ≤ _ := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right ((hsmall t htA envelopeChargeTrial).1 v i j) dist_nonneg
  · intro u i j
    calc
      _ ≤ ∫ v, ‖T v u i j‖ * δ ∂phaseTwo := integral_mono
        (kernelNorm_integrable hm hdR (measurable_id.prodMk measurable_const) i j)
        ((kernelNorm_integrable hTmeas hR (measurable_id.prodMk measurable_const) i j).mul_const δ)
        (fun v => hd v u i j)
      _ ≤ _ := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right ((hsmall t htA envelopeChargeTrial).2.1 u i j) dist_nonneg
  · intro v u i j
    calc
      _ ≤ (1 - ⟪v.val,u.val⟫_ℝ) * (‖T v u i j‖ * δ) :=
        mul_le_mul_of_nonneg_left (hd v u i j) (angleWeight v u).1
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((hsmall t htA envelopeChargeTrial).2.2 v u i j) dist_nonneg

private theorem orderedTrial_control_large (c : Constants) (A : CollisionData) {e : ℝ} (he : 0 < e) :
    ∃ R S W : ℝ, 0 ≤ S ∧ 0 ≤ W ∧ ∀ t ≥ e, ∀ r s : ChargeTrial,
      let B := orderedSG c (withTrialCharge A r) t
      let D := orderedSG c (withTrialCharge A s) t
      let δ := dist r s
      AngularEntryControl B R S W ∧ AngularEntryControl D R S W ∧
        AngularEntryControl (angularSub B D) (R*δ) (S*δ) (W*δ) := by
  obtain ⟨R, hR, henv⟩ := trialMixedEnvelope_bound_away_zero c A e he
  let S := R * phaseTwo.real univ
  let W := 2 * R
  refine ⟨R, S, W, by positivity, by dsimp [W]; positivity, ?_⟩
  intro t ht r s B D δ
  have ht₀ := he.trans_le ht
  have hbase (k : ChargeTrial) : AngularEntryControl (orderedSG c (withTrialCharge A k) t) R S W :=
    kernelControl_of_entry (measurable_ordered_fibre c (withTrialCharge A k) t)
      (fun v u i j => (orderedSG_trial_norm_le c A k ht₀ v u i j).trans (henv t ht v u i j))
  refine ⟨hbase r, hbase s, ?_⟩
  have hdiff := kernelControl_of_entry (R := R*δ) (T := angularSub B D)
    (fun i j => ((hbase r).meas i j).sub ((hbase s).meas i j))
    (fun v u i j => (orderedSG_trial_diff_le c A r s ht₀ v u i j).trans <|
      mul_le_mul_of_nonneg_right (henv t ht v u i j) dist_nonneg)
  dsimp only [S, W]
  simpa only [mul_right_comm R δ (phaseTwo.real univ), ← mul_assoc 2 R δ] using hdiff

private theorem weight_exp_of_control {B : AngularKernel} {R S W : ℝ}
    (h : AngularEntryControl B R S W) (hS : 0 ≤ S) (hW : 0 ≤ W) (v u : Angle) (i j : Hel) :
    (1 - ⟪v.val,u.val⟫_ℝ) * ‖angularSeries B v u i j‖ ≤ W * Real.exp (36*S) :=
  angularSeries_weighted_le h.meas h.entry hS hW h.row h.col h.weight v u i j

private def angularRead (B : AngularKernel) (v u : Angle) : ℝ :=
  ∑ i, ∑ j, ((1 - ⟪v.val,u.val⟫_ℝ) * ‖B v u i j‖) ^ 2

private theorem angularRead_meas (B : AngularKernel)
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j)) :
    Measurable (fun z : Angle × Angle => angularRead B z.1 z.2) := by
  have hv : Measurable (fun z : Angle × Angle => z.1.val) := measurable_subtype_coe.comp measurable_fst
  have hu : Measurable (fun z : Angle × Angle => z.2.val) := measurable_subtype_coe.comp measurable_snd
  have hw : Measurable (fun z : Angle × Angle => 1 - ⟪z.1.val,z.2.val⟫_ℝ) :=
    measurable_const.sub (hv.inner hu)
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (hw.mul (hm i j).norm).pow_const 2

private theorem angularRead_integrable (B : AngularKernel) {C : ℝ}
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (h : ∀ v u i j, (1 - ⟪v.val,u.val⟫_ℝ) * ‖B v u i j‖ ≤ C) :
    Integrable (fun z : Angle × Angle => angularRead B z.1 z.2) (phaseTwo.prod phaseTwo) := by
  refine Integrable.of_bound (angularRead_meas B hm).aestronglyMeasurable (81 * C^2)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by unfold angularRead; positivity)]
  unfold angularRead
  calc
    _ ≤ ∑ _i : Hel, ∑ _j : Hel, C^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact pow_le_pow_left₀ (mul_nonneg (angleWeight z.1 z.2).1 (norm_nonneg _)) (h _ _ _ _) _
    _ = _ := by norm_num [Hel, Axis, Fintype.card_prod, ← mul_assoc]

private theorem angularRead_row (B : AngularKernel) {C : ℝ}
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (h : ∀ v u i j, (1 - ⟪v.val,u.val⟫_ℝ) * ‖B v u i j‖ ≤ C) (v : Angle) :
    Integrable (angularRead B v) phaseTwo := by
  refine Integrable.of_bound ((angularRead_meas B hm).comp
    (measurable_const.prodMk measurable_id : Measurable fun u => (v,u))).aestronglyMeasurable
    (81 * C^2) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by unfold angularRead; positivity)]
  unfold angularRead
  calc
    _ ≤ ∑ _i : Hel, ∑ _j : Hel, C^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact pow_le_pow_left₀ (mul_nonneg (angleWeight v u).1 (norm_nonneg _)) (h _ _ _ _) _
    _ = _ := by norm_num [Hel, Axis, Fintype.card_prod, ← mul_assoc]

private theorem deflection_eq_angularRead (B : AngularKernel) (t : ℝ) :
    deflection B t = (t^2)⁻¹ * ∫ v, ∫ u, angularRead B v u ∂phaseTwo ∂phaseTwo := by
  unfold deflection angularRead
  simp only [mul_pow, Finset.mul_sum]

private theorem deflection_sub_le {B D : AngularKernel} {C E : ℝ}
    (hC : 0 ≤ C)
    (hmB : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hmD : ∀ i j, Measurable (fun z : Angle × Angle => D z.1 z.2 i j))
    (hB : ∀ v u i j, (1 - ⟪v.val,u.val⟫_ℝ) * ‖B v u i j‖ ≤ C)
    (hD : ∀ v u i j, (1 - ⟪v.val,u.val⟫_ℝ) * ‖D v u i j‖ ≤ C)
    (hd : ∀ v u i j, (1 - ⟪v.val,u.val⟫_ℝ) * ‖angularSub B D v u i j‖ ≤ E)
    (t : ℝ) :
    |deflection B t - deflection D t| ≤ (t^2)⁻¹ * (81 * (2*C*E) * phaseTwo.real univ ^ 2) := by
  let U := 81 * (2*C*E)
  have hpoint (v u : Angle) : |angularRead B v u - angularRead D v u| ≤ U := by
    let w := 1 - ⟪v.val,u.val⟫_ℝ
    have hw : 0 ≤ w := (angleWeight v u).1
    have hterm (i j : Hel) : |(w * ‖B v u i j‖)^2 - (w * ‖D v u i j‖)^2| ≤ 2*C*E := by
      let b := w * ‖B v u i j‖
      let d := w * ‖D v u i j‖
      change |b^2-d^2| ≤ _
      have h₀ : 0 ≤ b + d := add_nonneg (mul_nonneg hw (norm_nonneg _)) (mul_nonneg hw (norm_nonneg _))
      rw [show b^2-d^2 = (b+d)*(b-d) by ring, abs_mul, abs_of_nonneg h₀]
      have hs : b + d ≤ 2*C := by linarith only [hB v u i j, hD v u i j, show b = _ from rfl, show d = _ from rfl]
      have hdiff : |b-d| ≤ E := by
        dsimp only [b,d]
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
        exact (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) hw).trans (hd v u i j)
      exact mul_le_mul hs hdiff (abs_nonneg _) (by positivity)
    unfold angularRead
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Hel, ∑ _j : Hel, 2*C*E := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
      _ = U := by norm_num [U, Hel, Axis, Fintype.card_prod, ← mul_assoc]
  rw [deflection_eq_angularRead, deflection_eq_angularRead, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg t))
  rw [← integral_sub (angularRead_integrable B hmB hB).integral_prod_left
    (angularRead_integrable D hmD hD).integral_prod_left]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := U * phaseTwo.real univ)
    (Eventually.of_forall fun v => ?_)).trans_eq (by dsimp [U]; ring)
  rw [← integral_sub (angularRead_row B hmB hB v) (angularRead_row D hmD hD v)]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs]
    exact hpoint v u)

/-- A pointwise Lipschitz majorant, bounded at zero and integrable at infinity. -/
theorem trialDeflection_difference_envelope (c : Constants) (A : CollisionData) :
    ∃ e > (0 : ℝ), ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧
      (∀ r s, ∀ t ∈ Ioc 0 e, |trialDeflection c A r t - trialDeflection c A s t| ≤ P * dist r s) ∧
      ∀ r s, ∀ t ≥ e, |trialDeflection c A r t - trialDeflection c A s t| ≤ (Q / t^2) * dist r s := by
  obtain ⟨e, he, S₀, W₀, hS₀, hW₀, hlow⟩ := orderedTrial_control_small c A
  obtain ⟨R₁, S₁, W₁, hS₁, hW₁, hhigh⟩ := orderedTrial_control_large c A he
  let C₀ := W₀ * Real.exp (36*S₀)
  let C₁ := W₁ * Real.exp (36*S₁)
  let P := 81 * (2*C₀*C₀) * phaseTwo.real univ ^ 2
  let Q := 81 * (2*C₁*C₁) * phaseTwo.real univ ^ 2
  refine ⟨e, he, P, Q, by positivity, by positivity, ?_, ?_⟩
  · intro r s t ht
    obtain ⟨R, hR⟩ := hlow t ht
    obtain ⟨hB, hD, hΔ⟩ := hR r s
    have hWt : 0 ≤ W₀*t := mul_nonneg hW₀ ht.1.le
    have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have hCₜ : 0 ≤ C₀*t := mul_nonneg hC₀ ht.1.le
    let δ := dist r s
    let B := orderedSG c (withTrialCharge A r) t
    let D := orderedSG c (withTrialCharge A s) t
    have hB' (v u : Angle) (i j : Hel) :
        (1 - ⟪v.val,u.val⟫_ℝ) * ‖angularSeries B v u i j‖ ≤ C₀*t :=
      (weight_exp_of_control hB hS₀ hWt v u i j).trans_eq (by dsimp [C₀]; ring)
    have hD' (v u : Angle) (i j : Hel) :
        (1 - ⟪v.val,u.val⟫_ℝ) * ‖angularSeries D v u i j‖ ≤ C₀*t :=
      (weight_exp_of_control hD hS₀ hWt v u i j).trans_eq (by dsimp [C₀]; ring)
    have hd (v u : Angle) (i j : Hel) :
        (1 - ⟪v.val,u.val⟫_ℝ) * ‖angularSub (angularSeries B) (angularSeries D) v u i j‖ ≤ C₀*t*δ :=
      (angularSeries_sub_weight_le hB hD hΔ hS₀ hWt dist_nonneg v u i j).trans_eq (by
        dsimp [C₀, δ]
        ring)
    change |deflection (angularSeries B) t - deflection (angularSeries D) t| ≤ _
    refine (deflection_sub_le hCₜ
      (measurable_angularSeries hB.meas) (measurable_angularSeries hD.meas) hB' hD' hd t).trans_eq ?_
    dsimp [P, δ]
    field_simp [ht.1.ne']
  · intro r s t ht
    obtain ⟨hB, hD, hΔ⟩ := hhigh t ht r s
    have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
    let δ := dist r s
    let B := orderedSG c (withTrialCharge A r) t
    let D := orderedSG c (withTrialCharge A s) t
    have hB' (v u : Angle) (i j : Hel) :
        (1 - ⟪v.val,u.val⟫_ℝ) * ‖angularSeries B v u i j‖ ≤ C₁ :=
      weight_exp_of_control hB hS₁ hW₁ v u i j
    have hD' (v u : Angle) (i j : Hel) :
        (1 - ⟪v.val,u.val⟫_ℝ) * ‖angularSeries D v u i j‖ ≤ C₁ :=
      weight_exp_of_control hD hS₁ hW₁ v u i j
    have hd (v u : Angle) (i j : Hel) :
        (1 - ⟪v.val,u.val⟫_ℝ) * ‖angularSub (angularSeries B) (angularSeries D) v u i j‖ ≤ C₁*δ :=
      (angularSeries_sub_weight_le hB hD hΔ hS₁ hW₁ dist_nonneg v u i j).trans_eq (by dsimp [C₁, δ]; ring)
    change |deflection (angularSeries B) t - deflection (angularSeries D) t| ≤ _
    refine (deflection_sub_le hC₁
      (measurable_angularSeries hB.meas) (measurable_angularSeries hD.meas) hB' hD' hd t).trans_eq ?_
    dsimp [Q, δ]
    ring

private theorem union_trialIntervals {e : ℝ} (he : 0 < e) : Ioc 0 e ∪ Ioi e = Ioi 0 := by
  ext t
  simp only [mem_union, mem_Ioc, mem_Ioi]
  exact ⟨fun h => h.elim And.left he.trans, fun ht =>
    (le_or_gt t e).imp (fun h => ⟨ht, h⟩) id⟩

/-- The L¹ difference prerequisite of the canonical Banach theorem. -/
theorem trialDeflection_uniform_lipschitz (c : Constants) (A : CollisionData) :
    ∃ L : ℝ≥0, ∀ r s : ChargeTrial,
      (∫ t in Ioi 0, |trialDeflection c A r t - trialDeflection c A s t|) ≤ L * dist r s := by
  obtain ⟨e, he, P, Q, hP, hQ, hl, hh⟩ := trialDeflection_difference_envelope c A
  obtain ⟨_, hi⟩ := trialDeflection_uniform_mass c A
  let L : ℝ := P * e + Q * e⁻¹
  refine ⟨⟨L, by dsimp [L]; positivity⟩, ?_⟩
  intro r s
  let δ := dist r s
  let f := fun t => |trialDeflection c A r t - trialDeflection c A s t|
  have hI : IntegrableOn f (Ioi 0) := by
    change Integrable f (volume.restrict (Ioi (0 : ℝ)))
    simpa [f, Real.norm_eq_abs] using ((hi r).1.sub (hi s).1).norm
  have hfl : IntegrableOn f (Ioc 0 e) := hI.mono_set fun _ ht => ht.1
  have hfh : IntegrableOn f (Ioi e) := hI.mono_set fun _ ht => he.trans ht
  have htail : IntegrableOn (fun t : ℝ => (Q * δ) * t ^ (-2 : ℝ)) (Ioi e) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) he).const_mul _
  have hpow (t : ℝ) (ht : t ∈ Ioi e) : (Q * δ) * t ^ (-2 : ℝ) = (Q / t ^ 2) * δ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) from rfl, Real.rpow_neg (he.trans ht).le,
      Real.rpow_natCast, div_eq_mul_inv]
    ring
  rw [← union_trialIntervals he, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hfl hfh]
  have hm₀ : (∫ _t in Ioc 0 e, P * δ) = (P * e) * δ := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left he.le]
    ring
  have hm₁ : (∫ t in Ioi e, (Q * δ) * t ^ (-2 : ℝ)) = (Q * e⁻¹) * δ := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) he]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  change (∫ t in Ioc 0 e, f t) + (∫ t in Ioi e, f t) ≤ L * δ
  rw [show L * δ = _ + _ from add_mul _ _ _, ← hm₀, ← hm₁]
  exact add_le_add
    (setIntegral_mono_on hfl (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => hl r s t ht)
    (setIntegral_mono_on hfh htail measurableSet_Ioi fun t ht => (hh r s t ht.le).trans_eq (hpow t ht).symm)

theorem trialDeflection_bounds (c : Constants) (A : CollisionData) :
    Nonempty (ChargeDeflectionBounds (trialDeflection c A)) := by
  obtain ⟨B, hB⟩ := trialDeflection_uniform_mass c A
  obtain ⟨L, hL⟩ := trialDeflection_uniform_lipschitz c A
  exact ⟨⟨B, L, fun r => (hB r).1, fun r t _ => trialDeflection_nonneg c A r t,
    fun r => (hB r).2, hL⟩⟩

/-- Change only the positive spectral strength in the collision data. -/
def withSpectralStrength (A : CollisionData) {strength : ℝ} (hs : 0 < strength) : CollisionData :=
  { A with
    strength := strength
    positive := ⟨A.positive.1, hs, A.positive.2.2⟩ }

theorem trialDeflection_strength_invariant (c : Constants) (A : CollisionData)
    {strength : ℝ} (hs : 0 < strength) :
    trialDeflection c (withSpectralStrength A hs) = trialDeflection c A := rfl

/-- For each fixed canonical prescription, every sufficiently small positive
strength admits a unique charge in the normalized trial set. The strength
and trial charge are the only changed fields of the original collision data. -/
theorem existsUnique_orderedCharge_small_strength (c : Constants) (A : CollisionData) :
    ∃ ε > (0 : ℝ), ∀ (strength : ℝ) (hs : 0 < strength), strength < ε →
      ∃! r : ChargeTrial, ∀ z > (0 : ℝ),
        let B := withTrialCharge (withSpectralStrength A hs) r
        let f := fun t => deflection (orderedExponential c B t) t / (t + z / hStar)
        IntegrableOn f (Ioi 0) ∧
          (B.u z)⁻¹ = z⁻¹ + B.fixedPoint⁻¹ + B.strength * ∫ t in Ioi 0, f t := by
  obtain ⟨H⟩ := trialDeflection_bounds c A
  have hd : 0 < hStar := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  let G : ℝ := 1 + hStar * H.massBound + hStar * H.lipschitzBound
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨1 / (2*G), by positivity, ?_⟩
  intro strength hs hsmall
  have hgain : strength * G ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (show 0 < 2*G by positivity)).1 hsmall
    linarith only [h]
  let B := withSpectralStrength A hs
  let H' : ChargeDeflectionBounds (trialDeflection c B) := H
  have hm : strength * hStar * H'.massBound ≤ 1 := by
    have h : hStar * H.massBound ≤ G := by
      dsimp [G]
      linarith [show 0 ≤ hStar * (H.lipschitzBound : ℝ) by positivity]
    have hh := (mul_le_mul_of_nonneg_left h hs.le).trans hgain
    change strength * hStar * (H.massBound : ℝ) ≤ 1
    rw [mul_assoc]
    linarith
  have hl : strength * hStar * H'.lipschitzBound ≤ ((1/2 : ℝ≥0) : ℝ) := by
    have h : hStar * H.lipschitzBound ≤ G := by
      dsimp [G]
      linarith [show 0 ≤ hStar * (H.massBound : ℝ) by positivity]
    change strength * hStar * (H.lipschitzBound : ℝ) ≤ ((1/2 : ℝ≥0) : ℝ)
    rw [mul_assoc, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact (mul_le_mul_of_nonneg_left h hs.le).trans hgain
  exact existsUnique_orderedCharge c B H' hm hl (by norm_num)


end QG.Scalar.Scattering
