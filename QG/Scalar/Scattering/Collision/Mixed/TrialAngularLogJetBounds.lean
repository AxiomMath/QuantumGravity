import QG.Scalar.Scattering.Collision.Mixed.TrialAngularHigherLogJets
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentColumnSchur

/-! Small angular operator jets in the actual incident angular measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
open private physicalRestLogCentre exitNormedAlgebraReal exitContinuousSMulReal
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
attribute [local instance] exitNormedAlgebraReal exitContinuousSMulReal
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private angularPhase_integral_le from QG.Scalar.Scattering.Collision.Angular.AngularSchur
open private mixedRestBump_bound from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by unfold angularPhase; infer_instance

private theorem trialAngularLogJet_integral_le
    (f g : Angle → ℂ) (q C E S : ℝ) (hf : Measurable f) (hg : Measurable g)
    (hF : ∀ u, ‖f u‖ ≤ C) (hG : ∀ u, ‖g u‖ ≤ E)
    (hS : (∫ u, ‖g u‖ ∂phaseTwo) ≤ S)
    (h : ∀ u, ‖f u‖ ≤ ‖g u‖ + q) :
    (∫ u, ‖f u‖ ∂phaseTwo) ≤ S + phaseTwo.real univ * q := by
  have hi : Integrable (fun u => ‖g u‖) phaseTwo :=
    Integrable.of_bound hg.norm.aestronglyMeasurable E (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hG u)
  have hf' : Integrable (fun u => ‖f u‖) phaseTwo :=
    Integrable.of_bound hf.norm.aestronglyMeasurable C (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hF u)
  refine (integral_mono hf' (hi.add (integrable_const q)) h).trans ?_
  change (∫ u, ‖g u‖ + q ∂phaseTwo) ≤ _
  rw [integral_add hi (integrable_const q), integral_const, smul_eq_mul]
  exact add_le_add hS le_rfl

set_option maxHeartbeats 1200000 in
private theorem exists_trialAngularLogJet_schur (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ S ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ x, Real.exp x ≤ a →
      ∀ K : BoundedFibreKernel AngularIndex,
        (∀ v u, K.value v u = trialAngularHigherLogJet A c β k x v.1 u.1 v.2 u.2) →
        ‖K.columnOperator (H := RestHilbert.E) angularPhase‖ ≤
          9 * (S * (Real.exp x * (1+|x|)^k) * (1 + (Real.log (2 / Real.exp x))^2) +
            D * ‖iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x‖) := by
  obtain ⟨a,ha,S,hS,_,_,hOrd⟩ := exists_orderedSG_exp_logJet_measured A c hCharge k
  obtain ⟨D,hD,hBump⟩ := mixedRestBump_bound A c
  refine ⟨a,ha,S,hS,phaseTwo.real univ * D,by positivity,?_⟩
  intro x hx K hK
  obtain ⟨B,hc⟩ := (hOrd x hx).1
  let F (v u : Angle) (i j : Hel) := iteratedDeriv k (fun y => orderedSG c A (Real.exp y) v u i j) x
  let q := iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x
  let W := S * (Real.exp x * (1+|x|)^k) * (1 + (Real.log (2 / Real.exp x))^2)
  let H := W + phaseTwo.real univ * (‖q‖ * D)
  have hH : 0 ≤ 9 * H := by dsimp [H, W]; positivity
  have hb (v u : AngularIndex) : ‖K.value v u‖ ≤ ‖F v.1 u.1 v.2 u.2‖ + ‖q‖ * D := by
    rw [hK, trialAngularHigherLogJet]
    exact (norm_add_le _ _).trans (add_le_add_right
      ((norm_smul q _).trans_le (mul_le_mul_of_nonneg_left (hBump _ _ _ _) (norm_nonneg _))) _)
  have hr (v : AngularIndex) : (∫ u, ‖K.value v u‖ ∂angularPhase) ≤ 9 * H := by
    apply angularPhase_integral_le _ (K.measurable.comp (measurable_const.prodMk measurable_id)).norm
    · intro u
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact K.entry_le v u
    · intro j
      exact trialAngularLogJet_integral_le _ _ (‖q‖ * D) K.bound B W
        (K.measurable.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
        ((hc.meas v.2 j).comp (measurable_const.prodMk measurable_id))
        (fun u => K.entry_le v (u,j)) (fun u => hc.entry v.1 u v.2 j)
        (hc.row v.1 v.2 j) (fun u => hb v (u,j))
  have ht (u : AngularIndex) : (∫ v, ‖K.value v u‖ ∂angularPhase) ≤ 9 * H := by
    apply angularPhase_integral_le _ (K.measurable.comp (measurable_id.prodMk measurable_const)).norm
    · intro v
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact K.entry_le v u
    · intro i
      exact trialAngularLogJet_integral_le _ _ (‖q‖ * D) K.bound B W
        (K.measurable.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))
        ((hc.meas i u.2).comp (measurable_id.prodMk measurable_const))
        (fun v => K.entry_le (v,i) u) (fun v => hc.entry v u.1 i u.2)
        (hc.col u.1 i u.2) (fun v => hb (v,i) u)
  refine (K.norm_columnOperator_le_schur angularPhase hH hH (ae_of_all _ hr)
    (ae_of_all _ ht)).trans_eq ?_
  rw [← pow_two, Real.sqrt_sq hH]
  dsimp [H]
  ring

private theorem tendsto_trialAngularLogJet_price (k : ℕ) :
    Tendsto (fun x : ℝ => Real.exp x * (1+|x|)^k * (1+(Real.log (2/Real.exp x))^2)) atBot (𝓝 0) := by
  have h (j : ℕ) : Tendsto (fun x : ℝ => Real.exp x * (1-x)^j) atBot (𝓝 0) := by
    have hNeg : Tendsto (fun x : ℝ => 1-x) atBot atTop := by
      refine tendsto_atTop.mpr fun b => (eventually_le_atBot (1-b)).mono fun x hx => ?_
      linarith
    have hT := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hNeg
    have hT' := hT.const_mul (Real.exp 1)
    have hEq (x : ℝ) : Real.exp 1 * ((1-x)^j * Real.exp (-(1-x))) = Real.exp x * (1-x)^j := by
      rw [mul_comm ((1-x)^j), ← mul_assoc, ← Real.exp_add, show 1 + -(1-x) = x by ring]
    simpa only [Function.comp_apply, hEq, mul_zero] using hT'
  have hLog (x : ℝ) (hx : x ≤ 0) :
      1 + (Real.log (2 / Real.exp x))^2 ≤ (1 + (1+|Real.log 2|)^2) * (1-x)^2 := by
    rw [Real.log_div (by norm_num) (Real.exp_pos x).ne', Real.log_exp]
    have hb : |Real.log 2 - x| ≤ (1+|Real.log 2|)*(1-x) := by
      calc
        _ ≤ |Real.log 2| + |x| := abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonpos hx]; nlinarith [mul_nonneg (abs_nonneg (Real.log 2)) (neg_nonneg.mpr hx)]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs, mul_pow] at hs
    nlinarith [sq_nonneg x]
  have hT := (h (k+2)).const_mul (1 + (1+|Real.log 2|)^2)
  have hUpper : Tendsto (fun x : ℝ => Real.exp x * (1-x)^k *
      ((1+(1+|Real.log 2|)^2) * (1-x)^2)) atBot (𝓝 0) := by
    apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa only [mul_zero] using hT).congr'
    exact Eventually.of_forall fun x => by dsimp only; rw [pow_add]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
  · exact Eventually.of_forall fun x => by positivity
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    rw [abs_of_nonpos hx, show 1 + -x = 1-x by ring]
    exact mul_le_mul_of_nonneg_left (hLog x hx)
      (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (by linarith) _))

private theorem angularLogJet_price_le {S A L D p q : ℝ} (hD : 0 ≤ D) (h : p ≤ q) :
    9 * (S * A * L + D * p) ≤ 9 * (S * (A * L) + D * q) := by
  rw [mul_assoc S]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hD)) (by norm_num)

private theorem eventually_trialAngularLogJet_small_through (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (m : ℕ) (B ε : ℝ)
    (_hB : 0 ≤ B) (hε : 0 < ε)
    (hβ : ∀ k ≤ m, ∀ x, x < 0 →
      ‖iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x‖ ≤ B * Real.exp x) :
    ∀ᶠ x in atBot, ∀ k ≤ m, ∀ K : BoundedFibreKernel AngularIndex,
      (∀ v u, K.value v u = trialAngularHigherLogJet A c β k x v.1 u.1 v.2 u.2) →
      ‖K.columnOperator (H := RestHilbert.E) angularPhase‖ ≤ ε := by
  induction m with
  | zero =>
    obtain ⟨a,ha,S,hS,D,hD,h⟩ := exists_trialAngularLogJet_schur A c hCharge β 0
    have hLimit := (((tendsto_trialAngularLogJet_price 0).const_mul S).add
      ((Real.tendsto_exp_atBot.const_mul B).const_mul D)).const_mul 9
    simp only [mul_zero, add_zero] at hLimit
    filter_upwards [hLimit.eventually (Iio_mem_nhds hε), eventually_lt_atBot (min 0 (Real.log a))]
      with x hx ht k hk K hK
    have hk₀ := Nat.eq_zero_of_le_zero hk
    subst k
    have hxa := (Real.exp_lt_exp.mpr (ht.trans_le (min_le_right _ _))).le
    rw [Real.exp_log ha.1] at hxa
    refine (h x hxa K hK).trans ?_
    calc
      _ ≤ 9 * (S * (Real.exp x * (1 + |x|)^0 * (1 + (Real.log (2 / Real.exp x))^2)) +
          D * (B * Real.exp x)) := by
        exact angularLogJet_price_le hD (hβ 0 le_rfl x (ht.trans_le (min_le_left _ _)))
      _ ≤ ε := hx.le
  | succ m ih =>
    obtain ⟨a,ha,S,hS,D,hD,h⟩ := exists_trialAngularLogJet_schur A c hCharge β (m+1)
    have hLimit := (((tendsto_trialAngularLogJet_price (m+1)).const_mul S).add
      ((Real.tendsto_exp_atBot.const_mul B).const_mul D)).const_mul 9
    simp only [mul_zero, add_zero] at hLimit
    filter_upwards [ih (fun k hk => hβ k (hk.trans (Nat.le_succ m))),
      hLimit.eventually (Iio_mem_nhds hε), eventually_lt_atBot (min 0 (Real.log a))]
      with x hLow hx ht k hk K hK
    rcases eq_or_lt_of_le hk with rfl | hk
    · have hxa := (Real.exp_lt_exp.mpr (ht.trans_le (min_le_right _ _))).le
      rw [Real.exp_log ha.1] at hxa
      refine (h x hxa K hK).trans ?_
      calc
        _ ≤ 9 * (S * (Real.exp x * (1 + |x|)^(m+1) * (1 + (Real.log (2 / Real.exp x))^2)) +
            D * (B * Real.exp x)) := by
          exact angularLogJet_price_le hD (hβ (m+1) le_rfl x (ht.trans_le (min_le_left _ _)))
        _ ≤ ε := hx.le
    · exact hLow k (Nat.lt_succ_iff.mp hk) K hK

/-- All prescribed measured angular operator jets can be made uniformly
small at small positive mass. The same profile bound applies at each order. -/
theorem exists_trialAngularOperatorLogJets_small (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
    (m : ℕ) (hβLog : ContDiff ℝ m (fun y => β (Real.exp y))) {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε)
    (hProfile : ∀ k ≤ m, ∀ x, x < 0 →
      ‖iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x‖ ≤ B * Real.exp x) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ J : ℕ → ℝ → BoundedFibreKernel AngularIndex,
      (∀ x, J 0 x = trialMixedRestFibreKernel A c β hβ (physicalRestLogCentre c x)) ∧
      (∀ k < m, ∀ x, Real.exp x < a →
        HasDerivAt (fun y => (J k y).columnOperator (H := RestHilbert.E) angularPhase)
          ((J (k+1) x).columnOperator angularPhase) x) ∧
      (∀ k ≤ m, ∀ x, Real.exp x < a → ‖(J k x).columnOperator (H := RestHilbert.E) angularPhase‖ ≤ ε) ∧
      ContDiffOn ℝ m (fun x => (J 0 x).columnOperator (H := RestHilbert.E) angularPhase)
        {x | Real.exp x < a} := by
  obtain ⟨a,ha,J,hZero,hVal,hDer,hCont⟩ :=
    exists_trialAngularOperatorLogJets A c hCharge β hβ m hβLog
  obtain ⟨d,hd⟩ := eventually_atBot.mp
    (eventually_trialAngularLogJet_small_through A c hCharge β m B ε hB hε hProfile)
  refine ⟨min a (Real.exp d),⟨lt_min ha.1 (Real.exp_pos _),(min_le_left _ _).trans ha.2⟩,
    J,hZero,?_,?_,hCont.mono (fun x hx => show Real.exp x < a from
      (show Real.exp x < min a (Real.exp d) from hx).trans_le (min_le_left _ _))⟩
  · exact fun k hk x hx => hDer k hk x (hx.trans_le (min_le_left _ _))
  · intro k hk x hx
    exact hd x (Real.exp_le_exp.mp (hx.le.trans (min_le_right _ _))) k hk (J k x)
      (hVal k hk x (hx.trans_le (min_le_left _ _)))

end QG.Scalar.Scattering
