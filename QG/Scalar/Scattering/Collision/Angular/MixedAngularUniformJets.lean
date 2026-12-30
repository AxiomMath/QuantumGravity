import QG.Scalar.Scattering.Collision.Mixed.TrialAngularAllOrders
import QG.Scalar.Scattering.Collision.Angular.MixedAngularLogWeighted
import QG.Scalar.Scattering.Collision.Mixed.MixedTaylorAngular

/-! The logarithmic angular chart is independent of the differentiation
order. Half a power suffices for every Schur factor in the quadratic
tail. The single linear term keeps its sharper measured bound. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ContDiff

namespace QG.Scalar.Scattering
open ScalarModel

open private angularAllOrdersCap angularAllOrdersCap_mem exists_orderedSGLogJet_control_fixed
  from QG.Scalar.Scattering.Collision.Mixed.TrialAngularAllOrders
open private orderedSGLogJet from QG.Scalar.Scattering.Collision.Angular.MixedAngularLogMeasured
open private mixedRestBump_bound measurable_mixedRestBumpKernel angularEntryControl_add
  angularEntryControl_mono bornWeighted_memLp from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2
open private kernelControl_of_entry from QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionLipschitz

private local instance mixedChartTwoFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance mixedChartAngularFinite : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

private theorem exp_log_price_half (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x : ℝ, Real.exp x ≤ 1 →
      Real.exp x * (1+|x|)^k * (1+(Real.log (2/Real.exp x))^2) ≤ C * Real.exp (x/2) := by
  refine ⟨2^(k+2) * (k+2).factorial * Real.sqrt (2 * Real.exp 1),by positivity,?_⟩
  intro x hx
  let t := Real.exp x
  let L := Real.log (2/t)
  have ht : 0 < t := Real.exp_pos x
  have hlog : |x| ≤ L := by
    unfold L
    rw [abs_of_nonpos (Real.exp_le_one_iff.mp hx), Real.log_div two_ne_zero ht.ne',
      show Real.log t = x from Real.log_exp x]
    linarith [Real.log_nonneg one_le_two]
  have hL := (abs_nonneg x).trans hlog
  rw [Real.exp_half]
  calc
    _ = Real.sqrt t * ((1+|x|)^k * (1+L^2)) * Real.sqrt t := by
      rw [mul_comm _ (Real.sqrt t),← mul_assoc,Real.mul_self_sqrt ht.le,mul_assoc]
    _ ≤ Real.sqrt t * (1+L)^(k+2) * Real.sqrt t := by
      rw [pow_add]
      gcongr
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sqrt_mul_one_add_log_two_div_pow_le ⟨ht,hx⟩ (k+2)) (Real.sqrt_nonneg _)

variable (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)

include hCharge in
private theorem orderedSGLogJet_half_bound (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x, Real.exp x ≤ angularAllOrdersCap A →
      ∀ i ≤ k, ∃ R, AngularEntryControl (orderedSGLogJet A c i x) R
        (C * Real.exp (x/2)) (C * Real.exp (x/2)) := by
  have hone (i : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x, Real.exp x ≤ angularAllOrdersCap A →
      ∃ R, AngularEntryControl (orderedSGLogJet A c i x) R
        (C * Real.exp (x/2)) (C * Real.exp (x/2)) := by
    obtain ⟨S,hS,W,hW,h⟩ := exists_orderedSGLogJet_control_fixed A c hCharge i
    obtain ⟨C,hC,hb⟩ := exp_log_price_half i
    refine ⟨max S W * C,by positivity,fun x hx => ?_⟩
    obtain ⟨R,hR⟩ := h x hx
    have hcap := hb x (hx.trans (angularAllOrdersCap_mem A).2)
    have hl : Real.exp x * (1+|x|)^i ≤ C * Real.exp (x/2) :=
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))).trans hcap
    refine ⟨R,angularEntryControl_mono hR le_rfl ?_ ?_⟩
    · rw [mul_assoc S, mul_assoc (max S W)]
      exact mul_le_mul (le_max_left _ _) hcap (by positivity) (by positivity)
    · rw [mul_assoc (max S W)]
      exact mul_le_mul (le_max_right _ _) hl (by positivity) (by positivity)
  choose C hC h using hone
  refine ⟨∑ i ∈ Finset.range (k+1), C i, Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro x hx i hi
  obtain ⟨R,hR⟩ := h i x hx
  have hle := mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := C) (fun l _ => hC l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    (Real.exp_nonneg (x/2))
  exact ⟨R,angularEntryControl_mono hR le_rfl hle hle⟩

include hCharge in
private theorem orderedSGLogJet_linear_bound (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x, Real.exp x ≤ angularAllOrdersCap A →
      ∃ V : Lp ℂ 2 (angularPhase.prod angularPhase),
        (⇑V =ᵐ[angularPhase.prod angularPhase] fun z =>
          physicalMixedDeflectionWeight z *
            (Complex.I * orderedSGLogJet A c k x z.1.1 z.2.1 z.1.2 z.2.2)) ∧
        ‖V‖ ≤ C * Real.exp x := by
  obtain ⟨a,ha,N,hN,h⟩ := exists_orderedSG_exp_logJet_weighted_linear A c hCharge k
  obtain ⟨C,hC,hc⟩ := orderedSGLogJet_half_bound A c hCharge k
  refine ⟨max N (mixedAngularNormFactor*C / Real.sqrt a),hN.trans (le_max_left _ _),?_⟩
  intro x hx
  by_cases hs : Real.exp x ≤ a
  · obtain ⟨hV,hv⟩ := h x hs
    exact ⟨_,hV.coeFn_toLp,hv.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.exp_nonneg x))⟩
  obtain ⟨R,hR⟩ := hc x hx k le_rfl
  let J := orderedSGLogJet A c k x
  let V := fun z : AngularIndex × AngularIndex => physicalMixedDeflectionWeight z *
    (Complex.I * J z.1.1 z.2.1 z.1.2 z.2.2)
  have hV : MemLp V 2 (angularPhase.prod angularPhase) := bornWeighted_memLp J hR.meas hR.weight
  refine ⟨hV.toLp V,hV.coeFn_toLp,?_⟩
  have hmeas : ‖hV.toLp V‖ ≤ mixedAngularNormFactor * (C * Real.exp (x/2)) := by
    unfold mixedAngularNormFactor
    apply Lp.norm_le_of_ae_bound (by positivity : 0 ≤ C * Real.exp (x/2))
    filter_upwards [hV.coeFn_toLp] with z hz
    rw [hz]
    unfold V
    rw [physicalMixedDeflectionWeight, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (angularWeight_bounds z.1.1 z.2.1).1, norm_mul, Complex.norm_I, one_mul]
    exact hR.weight _ _ _ _
  refine hmeas.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (Real.exp_nonneg x)))
  have hsqrt := Real.sqrt_le_sqrt (le_of_not_ge hs)
  have hma := mixedAngularNormFactor_nonneg
  rw [Real.exp_half,div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr ha.1)]
  exact (mul_le_mul_of_nonneg_left hsqrt
    (mul_nonneg hma (mul_nonneg hC (Real.sqrt_nonneg _)))).trans_eq (by
      rw [mul_assoc, mul_assoc C, Real.mul_self_sqrt (Real.exp_nonneg _),mul_assoc])

private theorem trialAngularHigherLogJet_zero (k : ℕ) (x : ℝ) :
    trialAngularHigherLogJet A c (mixedLogLift 0) k x = orderedSGLogJet A c k x := by
  funext v u i j
  simp [trialAngularHigherLogJet,mixedLogLift_exp]

include hCharge in
private theorem trialAngularHigherLogJet_control (k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      (∀ i ≤ k, ∀ y, ‖iteratedDeriv i f y‖ ≤ B) →
      ∀ x, Real.exp x ≤ angularAllOrdersCap A →
        let J := trialAngularHigherLogJet A c (mixedLogLift f)
        let K := trialAngularHigherLogJet A c (mixedLogLift 0)
        let S := C * Real.exp (x/2)
        let D := C * Real.exp (5/2*x)
        (∀ i ≤ k, ∃ R, AngularEntryControl (J i x) R S S) ∧
        (∀ i ≤ k, ∃ R, AngularEntryControl (K i x) R S S) ∧
        (∀ i ≤ k, ∃ R, AngularEntryControl (angularSub (J i x) (K i x)) R D D) := by
  obtain ⟨S,hS,hBase⟩ := orderedSGLogJet_half_bound A c hCharge k
  obtain ⟨M,hM,hBump⟩ := mixedRestBump_bound A c
  let V := phaseTwo.real univ
  let H := (7/2 : ℝ)^k * B * M
  let D := H * max V 2
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hH : 0 ≤ H := by unfold H; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨S+D,by positivity,?_⟩
  intro f hf h x hx
  let q (i : ℕ) := iteratedDeriv i (fun y => Real.exp y * mixedLogLift f (Real.exp y)) x
  let L (i : ℕ) : AngularKernel := fun v u a b => q i • mixedRestBumpKernel A c v u a b
  have hp (i : ℕ) (hi : i ≤ k) :
      AngularEntryControl (L i) (H * Real.exp (5/2*x))
        (D * Real.exp (5/2*x)) (D * Real.exp (5/2*x)) := by
    have he (v u : Angle) (a b : Hel) : ‖L i v u a b‖ ≤ H * Real.exp (5/2*x) := by
      unfold L
      rw [norm_smul]
      exact (mul_le_mul (mixedLogLift_jets hf k hB h i hi x).2
        (hBump v u a b) (norm_nonneg _) (by positivity)).trans_eq (by unfold H; ring)
    refine angularEntryControl_mono (kernelControl_of_entry
      (fun a b => (measurable_mixedRestBumpKernel A c a b).const_smul (q i)) he) le_rfl ?_ ?_
    · rw [mul_right_comm H]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left V (2 : ℝ)) hH) (Real.exp_nonneg _)
    · rw [← mul_assoc,mul_comm _ H]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right V (2 : ℝ)) hH) (Real.exp_nonneg _)
  have hle : D * Real.exp (5/2*x) ≤ D * Real.exp (x/2) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith [Real.exp_le_one_iff.mp (hx.trans (angularAllOrdersCap_mem A).2)])) hD
  dsimp only
  simp_rw [trialAngularHigherLogJet_zero]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨R,hR⟩ := hBase x hx i hi
    rw [add_mul]
    exact ⟨_,angularEntryControl_mono (angularEntryControl_add hR (hp i hi)) le_rfl
      (add_le_add le_rfl hle) (add_le_add le_rfl hle)⟩
  · intro i hi
    obtain ⟨R,hR⟩ := hBase x hx i hi
    have ht := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := S) hD)
      (Real.exp_nonneg (x/2))
    exact ⟨R,angularEntryControl_mono hR le_rfl ht ht⟩
  · intro i hi
    have hd : angularSub (trialAngularHigherLogJet A c (mixedLogLift f) i x)
        (orderedSGLogJet A c i x) = L i := by
      funext v u a b
      exact add_sub_cancel_left _ _
    rw [hd]
    have ht := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (a := D) hS)
      (Real.exp_nonneg (5/2*x))
    exact ⟨_,angularEntryControl_mono (hp i hi) le_rfl ht ht⟩

end QG.Scalar.Scattering
