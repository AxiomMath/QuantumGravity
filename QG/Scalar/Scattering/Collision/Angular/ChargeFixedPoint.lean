import QG.Scalar.Scattering.Collision.Angular.Cutoffs
import QG.Scalar.Scattering.Collision.Angular.AngularTree
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-! The scalar charge equation as a contraction on normalized continuous trials. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

abbrev ChargeInterval := ↥(Icc (0 : ℝ) 1)

private def chargeZero : ChargeInterval := ⟨0, le_rfl, zero_le_one⟩
private def chargeOne : ChargeInterval := ⟨1, zero_le_one, le_rfl⟩

private def chargeTrials : Set C(ChargeInterval, ℝ) :=
  {f | f chargeZero = 1 ∧ f chargeOne = 1 ∧ ∀ x, f x ∈ Icc (1 / 2 : ℝ) 1}

/-- Normalized charge trials between one half and one, with value one at both
ends of the compactified positive axis. -/
abbrev ChargeTrial := ↥chargeTrials

private theorem isClosed_chargeTrials : IsClosed chargeTrials := by
  have h₀ : IsClosed {f : C(ChargeInterval, ℝ) | f chargeZero = 1} :=
    isClosed_eq (continuous_eval_const _) continuous_const
  have h₁ : IsClosed {f : C(ChargeInterval, ℝ) | f chargeOne = 1} :=
    isClosed_eq (continuous_eval_const _) continuous_const
  have h : IsClosed (⋂ x : ChargeInterval,
      {f : C(ChargeInterval, ℝ) | f x ∈ Icc (1 / 2 : ℝ) 1}) :=
    isClosed_iInter fun x => isClosed_Icc.preimage (continuous_eval_const x)
  convert h₀.inter (h₁.inter h) using 1
  ext f
  simp [chargeTrials]

private instance : CompleteSpace ChargeTrial := isClosed_chargeTrials.isComplete.completeSpace_coe

instance : Nonempty ChargeTrial := ⟨⟨1, by
  refine ⟨rfl, rfl, fun _ => ?_⟩
  exact ⟨by norm_num, le_rfl⟩⟩⟩

private def chargeCoordinate (z : ℝ) : ChargeInterval :=
  ⟨max z 0 / (max z 0 + 1), div_nonneg (le_max_right _ _) (by positivity),
    (div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one)⟩

private theorem chargeCoordinate_zero : chargeCoordinate 0 = chargeZero := Subtype.ext (by simp [chargeCoordinate, chargeZero])

private theorem continuous_chargeCoordinate : Continuous chargeCoordinate :=
  ((continuous_id.max continuous_const).div ((continuous_id.max continuous_const).add continuous_const)
    (fun z => by
      change max z 0 + 1 ≠ 0
      exact (add_pos_of_nonneg_of_pos (le_max_right z 0) one_pos).ne')).subtype_mk _

private theorem chargeCoordinate_tendsto_atTop : Tendsto chargeCoordinate atTop (𝓝 chargeOne) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_atTop_add_const_right (α := ℝ) atTop 1 tendsto_id))
  rw [sub_zero] at h
  apply tendsto_subtype_rng.mpr
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  change 1 - 1 / (z + 1) = max z 0 / (max z 0 + 1)
  rw [max_eq_left hz.le]
  field_simp [show z + 1 ≠ 0 by positivity]
  ring

private theorem chargeCoordinate_of_interior (x : ChargeInterval) (h₀ : 0 < x.val) (h₁ : x.val < 1) :
    chargeCoordinate (x.val / (1 - x.val)) = x := by
  have h₁' := sub_pos.mpr h₁
  apply Subtype.ext
  change max (x.val / (1 - x.val)) 0 / (max (x.val / (1 - x.val)) 0 + 1) = x.val
  rw [max_eq_left (div_nonneg h₀.le h₁'.le)]
  field_simp
  ring

/-- Recover the charge from the normalized function on the compactified axis. -/
def chargeValue (g : ℝ) (r : ChargeTrial) (z : ℝ) : ℝ :=
  trialCharge g z * r.val (chargeCoordinate z)

theorem chargeValue_spec (g : ℝ) (hg : 0 < g) (r : ChargeTrial) :
    (∀ z > 0, 0 < chargeValue g r z ∧ chargeValue g r z ≤ trialCharge g z) ∧
    ContinuousOn (chargeValue g r) (Ioi 0) ∧
    Tendsto (fun z => chargeValue g r z / z) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (chargeValue g r) atTop (𝓝 g) := by
  obtain ⟨hp, hc, hzero, hinf⟩ := trialCharge_spec g hg
  have hratio : Continuous (fun z => r.val (chargeCoordinate z)) :=
    r.val.continuous.comp continuous_chargeCoordinate
  refine ⟨?_, hc.mul hratio.continuousOn, ?_, ?_⟩
  · intro z hz
    have hr := r.property.2.2 (chargeCoordinate z)
    exact ⟨mul_pos (hp z hz) (lt_of_lt_of_le (by norm_num) hr.1),
      mul_le_of_le_one_right (hp z hz).le hr.2⟩
  · have h := hratio.continuousAt (x := (0 : ℝ)) |>.tendsto
    rw [chargeCoordinate_zero, r.property.1] at h
    simpa only [chargeValue, mul_div_right_comm, one_mul] using
      hzero.mul (h.mono_left nhdsWithin_le_nhds)
  · have h := r.val.continuous.continuousAt (x := chargeOne) |>.tendsto.comp chargeCoordinate_tendsto_atTop
    rw [r.property.2.1] at h
    change Tendsto (fun z => trialCharge g z * r.val (chargeCoordinate z)) atTop (𝓝 g)
    simpa only [mul_one, Function.comp_def] using hinf.mul h

/-- Integral bounds on the deflection densities that enter the charge equation. -/
structure ChargeDeflectionBounds (D : ChargeTrial → ℝ → ℝ) where
  massBound : ℝ≥0
  lipschitzBound : ℝ≥0
  integrable : ∀ r, IntegrableOn (D r) (Ioi 0)
  nonneg : ∀ r t, 0 < t → 0 ≤ D r t
  mass_le : ∀ r, (∫ t in Ioi 0, D r t) ≤ massBound
  difference_le : ∀ r s, (∫ t in Ioi 0, |D r t - D s t|) ≤ lipschitzBound * dist r s

private theorem charge_hStar_pos : 0 < hStar := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

private def chargeWeight (g : ℝ) (x : ChargeInterval) (t : ℝ) : ℝ :=
  g * x.val * (1 - x.val) / ((x.val + g * (1 - x.val)) * (t * (1 - x.val) + x.val / hStar))

private theorem chargeWeight_factors_pos {g t : ℝ} (hg : 0 < g) (ht : 0 < t) (x : ChargeInterval) :
    0 < x.val + g * (1 - x.val) ∧ 0 < t * (1 - x.val) + x.val / hStar := by
  have hx := x.property
  by_cases h : x.val = 1
  · rw [h, sub_self, mul_zero, mul_zero, add_zero, zero_add]
    exact ⟨one_pos, div_pos one_pos charge_hStar_pos⟩
  · have h₁ : 0 < 1 - x.val := sub_pos.mpr (lt_of_le_of_ne hx.2 h)
    exact ⟨add_pos_of_nonneg_of_pos hx.1 (mul_pos hg h₁),
      add_pos_of_pos_of_nonneg (mul_pos ht h₁) (div_nonneg hx.1 charge_hStar_pos.le)⟩

private theorem chargeWeight_bounds {g t : ℝ} (hg : 0 < g) (ht : 0 < t) (x : ChargeInterval) :
    0 ≤ chargeWeight g x t ∧ chargeWeight g x t ≤ hStar := by
  have hx := x.property
  have h₁ := sub_nonneg.mpr hx.2
  have ⟨hp, hq⟩ := chargeWeight_factors_pos hg ht x
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg hg.le hx.1) h₁) (mul_nonneg hp.le hq.le)
  · unfold chargeWeight
    apply (div_le_iff₀ (mul_pos hp hq)).2
    calc
      _ = hStar * ((g * (1 - x.val)) * (x.val / hStar)) := by
        field_simp [charge_hStar_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (le_add_of_nonneg_left hx.1) (le_add_of_nonneg_left (mul_nonneg ht.le h₁))
          (div_nonneg hx.1 charge_hStar_pos.le) hp.le) charge_hStar_pos.le

private theorem measurable_chargeWeight (g : ℝ) (x : ChargeInterval) :
    Measurable (chargeWeight g x) := by unfold chargeWeight; fun_prop

private theorem continuous_chargeWeight {g t : ℝ} (hg : 0 < g) (ht : 0 < t) :
    Continuous (fun x => chargeWeight g x t) := by
  have h (x : ChargeInterval) := chargeWeight_factors_pos hg ht x
  unfold chargeWeight
  exact (by fun_prop : Continuous (fun x : ChargeInterval => g * x.val * (1 - x.val))).div
    (by fun_prop) (fun x => mul_ne_zero (h x).1.ne' (h x).2.ne')

private theorem integrable_chargeWeight {g : ℝ} (hg : 0 < g) (x : ChargeInterval) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) : IntegrableOn (fun t => chargeWeight g x t * f t) (Ioi 0) := by
  refine (hf.norm.const_mul hStar).mono' ((measurable_chargeWeight g x).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := chargeWeight_bounds hg ht x
  rw [norm_mul, Real.norm_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)

private def chargeMoment (g : ℝ) (f : ℝ → ℝ) (x : ChargeInterval) : ℝ :=
  ∫ t in Ioi 0, chargeWeight g x t * f t

private theorem continuous_chargeMoment {g : ℝ} (hg : 0 < g) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) : Continuous (chargeMoment g f) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_integral_filter_of_dominated_convergence (fun t => hStar * ‖f t‖)
    (Eventually.of_forall fun y => (integrable_chargeWeight hg y hf).aestronglyMeasurable) ?_
    (hf.norm.const_mul hStar) ?_
  · apply Eventually.of_forall
    intro y
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := chargeWeight_bounds hg ht y
    rw [norm_mul, Real.norm_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ((continuous_chargeWeight hg ht).mul continuous_const).continuousAt

private theorem chargeMoment_bounds {D : ChargeTrial → ℝ → ℝ} (H : ChargeDeflectionBounds D)
    {g : ℝ} (hg : 0 < g) (r : ChargeTrial) (x : ChargeInterval) :
    0 ≤ chargeMoment g (D r) x ∧ chargeMoment g (D r) x ≤ hStar * H.massBound := by
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (chargeWeight_bounds hg ht x).1 (H.nonneg r t ht)
  · calc
      _ ≤ ∫ t in Ioi 0, hStar * D r t := by
        refine setIntegral_mono_on (integrable_chargeWeight hg x (H.integrable r))
          ((H.integrable r).const_mul _) measurableSet_Ioi fun t ht => ?_
        exact mul_le_mul_of_nonneg_right (chargeWeight_bounds hg ht x).2 (H.nonneg r t ht)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (H.mass_le r) charge_hStar_pos.le

private theorem chargeMoment_lipschitz {D : ChargeTrial → ℝ → ℝ} (H : ChargeDeflectionBounds D)
    {g : ℝ} (hg : 0 < g) (r s : ChargeTrial) (x : ChargeInterval) :
    ‖chargeMoment g (D r) x - chargeMoment g (D s) x‖ ≤ hStar * H.lipschitzBound * dist r s := by
  unfold chargeMoment
  rw [← integral_sub (integrable_chargeWeight hg x (H.integrable r))
    (integrable_chargeWeight hg x (H.integrable s))]
  calc
    _ ≤ ∫ t in Ioi 0, hStar * ‖D r t - D s t‖ := by
      apply norm_integral_le_of_norm_le (((H.integrable r).sub (H.integrable s)).norm.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change ‖chargeWeight g x t * D r t - chargeWeight g x t * D s t‖ ≤ _
      have h := chargeWeight_bounds hg ht x
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg h.1]
      exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (H.difference_le r s) charge_hStar_pos.le

private theorem chargeMoment_zero (g : ℝ) (f : ℝ → ℝ) : chargeMoment g f chargeZero = 0 := by
  simp [chargeMoment, chargeWeight, chargeZero]

private theorem chargeMoment_one (g : ℝ) (f : ℝ → ℝ) : chargeMoment g f chargeOne = 0 := by
  simp [chargeMoment, chargeWeight, chargeOne]

/-- The normalized reciprocal update, including its values at both endpoints. -/
def chargeUpdate {D : ChargeTrial → ℝ → ℝ} (H : ChargeDeflectionBounds D)
    {g strength : ℝ} (hg : 0 < g) (hs : 0 ≤ strength)
    (hmass : strength * hStar * H.massBound ≤ 1) (r : ChargeTrial) : ChargeTrial := by
  let a (x : ChargeInterval) := 1 + strength * chargeMoment g (D r) x
  have hcont : Continuous a := continuous_const.add
    (continuous_const.mul (continuous_chargeMoment hg (H.integrable r)))
  have ha (x) : 1 ≤ a x ∧ a x ≤ 2 := by
    have h := chargeMoment_bounds H hg r x
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hs h.1)
    · have h' := mul_le_mul_of_nonneg_left h.2 hs
      dsimp [a]
      nlinarith only [h', hmass]
  refine ⟨⟨fun x => (a x)⁻¹, hcont.inv₀ (fun x => (zero_lt_one.trans_le (ha x).1).ne')⟩,
    ?_, ?_, ?_⟩
  · change (1 + strength * chargeMoment g (D r) chargeZero)⁻¹ = 1
    simp [chargeMoment_zero]
  · change (1 + strength * chargeMoment g (D r) chargeOne)⁻¹ = 1
    simp [chargeMoment_one]
  · intro x
    change (1 / 2 : ℝ) ≤ (a x)⁻¹ ∧ (a x)⁻¹ ≤ 1
    have hpos := zero_lt_one.trans_le (ha x).1
    constructor
    · rw [← one_div]
      exact one_div_le_one_div_of_le hpos (ha x).2
    · exact inv_le_one_of_one_le₀ (ha x).1

private theorem norm_inv_sub_inv_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ‖a⁻¹ - b⁻¹‖ ≤ ‖a - b‖ := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  have hprod : 1 ≤ a * b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp [ha'.ne', hb'.ne'],
    norm_div, Real.norm_of_nonneg (mul_nonneg ha'.le hb'.le), norm_sub_rev]
  exact div_le_self (norm_nonneg _) hprod

theorem chargeUpdate_contracting {D : ChargeTrial → ℝ → ℝ} (H : ChargeDeflectionBounds D)
    {g strength : ℝ} (hg : 0 < g) (hs : 0 ≤ strength)
    (hmass : strength * hStar * H.massBound ≤ 1)
    {K : ℝ≥0} (hK : strength * hStar * H.lipschitzBound ≤ K) (hK₁ : K < 1) :
    ContractingWith K (chargeUpdate H hg hs hmass) := by
  refine ⟨hK₁, LipschitzWith.of_dist_le_mul fun r s => ?_⟩
  change dist (chargeUpdate H hg hs hmass r).val (chargeUpdate H hg hs hmass s).val ≤
    (K : ℝ) * dist r s
  apply (ContinuousMap.dist_le (by positivity)).2
  intro x
  let a := chargeMoment g (D r) x
  let b := chargeMoment g (D s) x
  change dist ((1 + strength * a)⁻¹) ((1 + strength * b)⁻¹) ≤ _
  rw [dist_eq_norm]
  have ha : 1 ≤ 1 + strength * a :=
    le_add_of_nonneg_right (mul_nonneg hs (chargeMoment_bounds H hg r x).1)
  have hb : 1 ≤ 1 + strength * b :=
    le_add_of_nonneg_right (mul_nonneg hs (chargeMoment_bounds H hg s x).1)
  calc
    _ ≤ ‖(1 + strength * a) - (1 + strength * b)‖ := norm_inv_sub_inv_le ha hb
    _ = strength * ‖a - b‖ := by
      rw [show (1 + strength * a) - (1 + strength * b) = strength * (a - b) by ring, norm_mul,
        Real.norm_of_nonneg hs]
    _ ≤ strength * (hStar * H.lipschitzBound * dist r s) :=
      mul_le_mul_of_nonneg_left (chargeMoment_lipschitz H hg r s x) hs
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hK dist_nonneg

private theorem chargeWeight_coordinate {g z t : ℝ} (hg : 0 < g) (hz : 0 < z) (ht : 0 < t) :
    chargeWeight g (chargeCoordinate z) t = trialCharge g z / (t + z / hStar) := by
  have h : ((chargeCoordinate z : ChargeInterval) : ℝ) = z / (z + 1) := by
    change max z 0 / (max z 0 + 1) = _
    rw [max_eq_left hz.le]
  have h₁ : 0 < z + 1 := by positivity
  have h₂ : 1 - z / (z + 1) = 1 / (z + 1) := by
    field_simp [h₁.ne']
    ring
  unfold chargeWeight trialCharge
  rw [h, h₂]
  have h₃ : 0 < z / (z + 1) + g * (1 / (z + 1)) := by positivity
  have h₄ : 0 < t * (1 / (z + 1)) + z / (z + 1) / hStar := by
    exact add_pos (mul_pos ht (one_div_pos.mpr h₁))
      (div_pos (div_pos hz h₁) charge_hStar_pos)
  have h₅ : 0 < t + z / hStar := add_pos ht (div_pos hz charge_hStar_pos)
  field_simp [h₁.ne', h₃.ne', h₄.ne', h₅.ne', (add_pos hz hg).ne', charge_hStar_pos.ne']

private theorem integrable_chargeIntegrand {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => f t / (t + z / hStar)) (Ioi 0) := by
  have h₀ : 0 < z / hStar := div_pos hz charge_hStar_pos
  refine (hf.norm.const_mul (z / hStar)⁻¹).mono'
    (by
      simp only [div_eq_mul_inv]
      exact hf.aestronglyMeasurable.mul (measurable_id.add measurable_const).inv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hle : z / hStar ≤ t + z / hStar := le_add_of_nonneg_left (le_of_lt ht)
  rw [norm_div, Real.norm_of_nonneg (h₀.le.trans hle), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_le_inv₀ (h₀.trans_le hle) h₀ |>.2 hle) (norm_nonneg _)

private theorem chargeMoment_coordinate {g z : ℝ} (hg : 0 < g) (hz : 0 < z) (f : ℝ → ℝ) :
    chargeMoment g f (chargeCoordinate z) = trialCharge g z *
      ∫ t in Ioi 0, f t / (t + z / hStar) := by
  unfold chargeMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [chargeWeight_coordinate hg hz ht]
  ring

/-- The scalar positive spectral equation, with the measure and kernel of `DeflectionLaw`.
-/
def ChargeEquation (g strength : ℝ) (D : ChargeTrial → ℝ → ℝ) (r : ChargeTrial) : Prop :=
  ∀ z > (0 : ℝ),
    let f := fun t => D r t / (t + z / hStar)
    IntegrableOn f (Ioi 0) ∧
      (chargeValue g r z)⁻¹ = z⁻¹ + g⁻¹ + strength * ∫ t in Ioi 0, f t

private theorem chargeEquation_point {g strength z : ℝ} (hg : 0 < g) (hz : 0 < z)
    (D : ChargeTrial → ℝ → ℝ) (r : ChargeTrial) :
    (chargeValue g r z)⁻¹ = z⁻¹ + g⁻¹ + strength * (∫ t in Ioi 0, D r t / (t + z / hStar)) ↔
      r.val (chargeCoordinate z) = (1 + strength * chargeMoment g (D r) (chargeCoordinate z))⁻¹ := by
  have hpos := (trialCharge_spec g hg).1 z hz
  have htrial : (trialCharge g z)⁻¹ = z⁻¹ + g⁻¹ := by
    unfold trialCharge
    field_simp [hz.ne', hg.ne', (add_pos hz hg).ne']
    ring
  rw [chargeMoment_coordinate hg hz, ← htrial]
  let b := trialCharge g z
  let I := ∫ t in Ioi 0, D r t / (t + z / hStar)
  change (b * r.val (chargeCoordinate z))⁻¹ = b⁻¹ + strength * I ↔
    r.val (chargeCoordinate z) = (1 + strength * (b * I))⁻¹
  have hfactor : b⁻¹ + strength * I = b⁻¹ * (1 + strength * (b * I)) := by
    have hb : b ≠ 0 := hpos.ne'
    field_simp [hb]
  rw [mul_inv, hfactor, mul_right_inj' (inv_ne_zero hpos.ne')]
  constructor <;> intro h <;> simpa only [inv_inv] using congrArg (fun a : ℝ => a⁻¹) h

theorem chargeEquation_iff_fixed {D : ChargeTrial → ℝ → ℝ} (H : ChargeDeflectionBounds D)
    {g strength : ℝ} (hg : 0 < g) (hs : 0 ≤ strength)
    (hmass : strength * hStar * H.massBound ≤ 1) (r : ChargeTrial) :
    ChargeEquation g strength D r ↔ IsFixedPt (chargeUpdate H hg hs hmass) r := by
  constructor
  · intro h
    apply Subtype.ext
    ext x
    by_cases h₀ : x.val = 0
    · have hx : x = chargeZero := Subtype.ext h₀
      subst x
      exact (chargeUpdate H hg hs hmass r).property.1.trans r.property.1.symm
    by_cases h₁ : x.val = 1
    · have hx : x = chargeOne := Subtype.ext h₁
      subst x
      exact (chargeUpdate H hg hs hmass r).property.2.1.trans r.property.2.1.symm
    have hz₀ := lt_of_le_of_ne x.property.1 (Ne.symm h₀)
    have hz₁ := lt_of_le_of_ne x.property.2 h₁
    let z := x.val / (1 - x.val)
    have hz : 0 < z := div_pos hz₀ (sub_pos.mpr hz₁)
    have hx : chargeCoordinate z = x := chargeCoordinate_of_interior x hz₀ hz₁
    have hpoint := (chargeEquation_point hg hz D r).1 (h z hz).2
    rw [hx] at hpoint
    exact hpoint.symm
  · intro h z hz
    refine ⟨integrable_chargeIntegrand (H.integrable r) hz, (chargeEquation_point hg hz D r).2 ?_⟩
    exact (congrArg (fun y : ChargeTrial => y.val (chargeCoordinate z)) h.eq).symm

/-- Change only the trial charge in the canonical collision data. -/
def withTrialCharge (A : CollisionData) (r : ChargeTrial) : CollisionData :=
  { A with
    u := chargeValue A.fixedPoint r
    positive := by
      obtain ⟨hp, hc, hzero, hinf⟩ := chargeValue_spec A.fixedPoint A.positive.1 r
      exact ⟨A.positive.1, A.positive.2.1, fun z hz => (hp z hz).1, hc, hzero, hinf⟩ }

/-- Deflection of the actual unadjusted mixed angular exponential on each trial. -/
def trialDeflection (c : Constants) (A : CollisionData) (r : ChargeTrial) (t : ℝ) : ℝ :=
  deflection (orderedExponential c (withTrialCharge A r) t) t

/-- Conditional Banach theorem for the ordered deflection in the canonical
collision data. The outstanding hypotheses concern only integral bounds on
the angular deflections and the corresponding gain. -/
theorem existsUnique_orderedCharge (c : Constants) (A : CollisionData)
    (H : ChargeDeflectionBounds (trialDeflection c A))
    (hmass : A.strength * hStar * H.massBound ≤ 1)
    {K : ℝ≥0} (hK : A.strength * hStar * H.lipschitzBound ≤ K) (hK₁ : K < 1) :
    ∃! r : ChargeTrial, ∀ z > (0 : ℝ),
      let B := withTrialCharge A r
      let f := fun t => deflection (orderedExponential c B t) t / (t + z / hStar)
      IntegrableOn f (Ioi 0) ∧
        (B.u z)⁻¹ = z⁻¹ + B.fixedPoint⁻¹ + B.strength * ∫ t in Ioi 0, f t := by
  change ∃! r, ChargeEquation A.fixedPoint A.strength (trialDeflection c A) r
  have hcontract := chargeUpdate_contracting H A.positive.1 A.positive.2.1.le hmass hK hK₁
  let r := hcontract.fixedPoint
  refine ⟨r, (chargeEquation_iff_fixed H A.positive.1 A.positive.2.1.le hmass r).2
    hcontract.fixedPoint_isFixedPt, ?_⟩
  intro s hs
  exact hcontract.fixedPoint_unique
    ((chargeEquation_iff_fixed H A.positive.1 A.positive.2.1.le hmass s).1 hs)


end QG.Scalar.Scattering
