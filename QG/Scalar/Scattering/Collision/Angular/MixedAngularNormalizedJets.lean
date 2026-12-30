import QG.Scalar.Scattering.Collision.Angular.MixedAngularUniformJets
import QG.Scalar.Scattering.Collision.Angular.AngularSeriesJet

/-! Uniform derivatives of the two exact normalized angular columns.
The incident mass is the same at both ends of each column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private angularAllOrdersCap angularAllOrdersCap_mem
  exists_trialAngularHigherLogJet_fixed_envelope from QG.Scalar.Scattering.Collision.Mixed.TrialAngularAllOrders
open private hasDerivAt_trialAngularHigherLogJet measurable_trialAngularHigherLogJet
  from QG.Scalar.Scattering.Collision.Mixed.TrialAngularHigherLogJets
open private orderedSGLogJet from QG.Scalar.Scattering.Collision.Angular.MixedAngularLogMeasured
open private trialAngularHigherLogJet_zero trialAngularHigherLogJet_control
  orderedSGLogJet_linear_bound from QG.Scalar.Scattering.Collision.Angular.MixedAngularUniformJets
open private angularEntryControl_mono from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2
open private weightedAngularColumn trialMixedExponentialFibre
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
open private physicalRestLogCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative

local notation "Column" => Lp ℂ 2 (angularPhase.prod angularPhase)

/-- Smooth normalized log profiles, with one finite bound per jet.
A profile can represent either a trial or a local Taylor substitution. -/
structure MixedLogTest (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bounds : ∀ k, ∃ B ≥ (0 : ℝ), ∀ i ≤ k, ∀ y, ‖iteratedDeriv i f y‖ ≤ B

theorem MixedLogRegular.test {T : ℝ} {r : MixedAdjustmentTrial T} (hr : MixedLogRegular r) :
    MixedLogTest (mixedAdjustmentLogProfile r) := ⟨hr.1,hr.bounds⟩

theorem mixedTaylorAngular_test {T : ℝ} {r : MixedAdjustmentTrial T} (hr : MixedLogRegular r)
    (j : ℕ) (x : ℝ) : MixedLogTest (mixedTaylorAngular r j x) := by
  obtain ⟨D,hD,h⟩ := hr.bounds j
  refine ⟨mixedTaylorAngular_smooth r j x,fun k => ?_⟩
  obtain ⟨C,hC,hk⟩ := mixedTaylorAngular_bound j k
  exact ⟨D*C,by positivity,hk r hD x (fun i hi => h i hi.le x)⟩

private theorem mixedLogTest_zero : MixedLogTest 0 :=
  ⟨contDiff_const (c := (0 : ℝ)),fun k => ⟨0,le_rfl,by simp⟩⟩

variable (A : CollisionData) (c : Constants)

private def angularLogColumn {f : ℝ → ℝ} (hf : MixedLogTest f) (x : ℝ) : Column :=
  weightedAngularColumn (trialMixedExponentialFibre A c (mixedLogLift f)
    (mixedLogLift_continuousOn hf.smooth.continuous) (physicalRestLogCentre c x))

/-- The angular reference divided by the mass parameter. -/
def mixedAngularReference (x : ℝ) : Column :=
  Real.exp (-1*x) • angularLogColumn A c mixedLogTest_zero x

/-- The adjusted angular increment divided by the mass parameter and
the profile weight. The subtraction occurs in the measured space. -/
def mixedAngularVariation {f : ℝ → ℝ} (hf : MixedLogTest f) (x : ℝ) : Column :=
  Real.exp (-(5/2)*x) •
    (angularLogColumn A c hf x - angularLogColumn A c mixedLogTest_zero x)

private def angularChart (A : CollisionData) := {x : ℝ | Real.exp x < angularAllOrdersCap A}

private theorem isOpen_angularChart : IsOpen (angularChart A) :=
  isOpen_lt Real.continuous_exp continuous_const

variable (hCharge : OrderedChargeEquation c A)

include hCharge in
private theorem angularLogColumn_jet {f : ℝ → ℝ} (hf : MixedLogTest f) :
    AngularSeriesJet (angularChart A) (trialAngularHigherLogJet A c (mixedLogLift f))
      (angularLogColumn A c hf) := by
  have hLog := mixedLogLift_smooth hf.smooth
  refine ⟨fun k x _ => hasDerivAt_trialAngularHigherLogJet A c hCharge _
    k (contDiff_infty.mp hLog (k+1)) x,
    fun k x _ => measurable_trialAngularHigherLogJet A c hCharge _ k x,?_,?_,?_⟩
  · intro k
    obtain ⟨E,hE,_,h⟩ := exists_trialAngularHigherLogJet_fixed_envelope A c hCharge
      _ k (contDiff_infty.mp hLog k)
    exact ⟨E,hE,fun x hx => h x (le_of_lt hx)⟩
  · intro k
    obtain ⟨B,hB,hb⟩ := hf.bounds k
    obtain ⟨C,hC,h⟩ := trialAngularHigherLogJet_control A c hCharge k hB
    refine ⟨C,hC,?_⟩
    intro x hx i hi
    have he : Real.exp x ≤ angularAllOrdersCap A := le_of_lt hx
    obtain ⟨R,hR⟩ := (h f hf.smooth hb x he).1 i hi
    have hle : C * Real.exp (x/2) ≤ C :=
      mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (Real.exp_le_one_iff.mp (he.trans (angularAllOrdersCap_mem A).2)) zero_le_two))
    exact ⟨R,angularEntryControl_mono hR le_rfl hle hle⟩
  · intro x _
    have hJ : trialAngularHigherLogJet A c (mixedLogLift f) 0 x =
        trialMixedRestAngularKernel A c (mixedLogLift f) (physicalRestLogCentre c x) := by
      funext v u i j
      rw [physicalRestLogCentre,trialMixedRestAngularKernel_restCentre_apply A c _ (Real.exp_pos x)]
      simp only [trialAngularHigherLogJet,orderedSGLogJet,iteratedDeriv_zero]
    rw [hJ]
    exact (deflectionWeighted_memLp (trialMixedExponentialFibre A c (mixedLogLift f)
      (mixedLogLift_continuousOn hf.smooth.continuous) (physicalRestLogCentre c x))).coeFn_toLp

include hCharge in
private theorem angularLogColumn_bounds (k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ L ≥ (0 : ℝ), ∀ {f : ℝ → ℝ} (hf : MixedLogTest f),
      (∀ i ≤ k, ∀ y, ‖iteratedDeriv i f y‖ ≤ B) →
      ∀ x ∈ angularChart A, ∀ i ≤ k,
        ‖iteratedDeriv i (angularLogColumn A c mixedLogTest_zero) x‖ ≤ L * Real.exp x ∧
        ‖iteratedDeriv i (angularLogColumn A c hf - angularLogColumn A c mixedLogTest_zero) x‖ ≤
          L * Real.exp (5/2*x) := by
  obtain ⟨C,hC,h⟩ := trialAngularHigherLogJet_control A c hCharge k hB
  choose N hn hlin using orderedSGLogJet_linear_bound A c hCharge
  let Z := ∑ i ∈ Finset.range (k+1), N i
  let K := 72 * (2 : ℝ)^k * C
  let W := mixedAngularNormFactor * C * Real.exp K
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ => hn i
  have hK : 0 ≤ K := by unfold K; positivity
  have hM := mixedAngularNormFactor_nonneg
  have hW : 0 ≤ W := by unfold W; positivity
  refine ⟨max (Z+W*K) W,by positivity,?_⟩
  intro f hf hBf x hx i hi
  have he : Real.exp x ≤ angularAllOrdersCap A := le_of_lt hx
  have hJet := angularLogColumn_jet A c hCharge hf
  have hRef := angularLogColumn_jet A c hCharge mixedLogTest_zero
  obtain ⟨hJ,hR,hD⟩ := h f hf.smooth hBf x he
  let S := C * Real.exp (x/2)
  let t := 72 * (2 : ℝ)^i * S
  have hS : 0 ≤ S := by unfold S; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ K * Real.exp (x/2) := by
    unfold t S K
    rw [← mul_assoc]
    gcongr
    norm_num
  have htK : t ≤ K := ht'.trans (mul_le_of_le_one_right hK (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg
        (Real.exp_le_one_iff.mp (he.trans (angularAllOrdersCap_mem A).2)) zero_le_two)))
  constructor
  · obtain ⟨V,hV,hVn⟩ := hlin i x he
    rw [← trialAngularHigherLogJet_zero] at hV
    refine (hRef.norm_iteratedDeriv_le (isOpen_angularChart A) (k := i) (V := V) hx hS
      (fun j hj => hR j (hj.trans hi)) hV).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg x))
    rw [add_mul]
    refine add_le_add (hVn.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := N) (fun n _ => hn n) (Finset.mem_range.mpr
        (Nat.lt_succ_of_le hi))) (Real.exp_nonneg _))) ?_
    have hexp : Real.exp t - 1 ≤ (K * Real.exp (x/2)) * Real.exp K := by
      have haux := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_nonneg t)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at haux
      exact le_trans (by linarith : Real.exp t - 1 ≤ t * Real.exp t)
        (mul_le_mul ht' (Real.exp_le_exp.mpr htK) (Real.exp_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left hexp (mul_nonneg hM hS)).trans_eq ?_
    have hx2 : Real.exp (x/2) * Real.exp (x/2) = Real.exp x := by
      rw [← Real.exp_add,add_halves]
    unfold S W
    conv => rhs; rw [← hx2]
    ring
  · refine (hJet.norm_iteratedDeriv_sub_le hRef (isOpen_angularChart A) (k := i) hx hS
      (show 0 ≤ C * Real.exp (5/2*x) by positivity)
      (fun j hj => hJ j (hj.trans hi)) (fun j hj => hR j (hj.trans hi))
      (fun j hj => hD j (hj.trans hi))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htK)
      (mul_nonneg hM (by positivity))).trans_eq (by unfold W; ring)

include hCharge in
/-- A common open mass chart, independent of both the derivative order and
the profile. Each bound only uses the normalized input jets through its order. -/
theorem mixedAngularNormalizedJets :
    let s := {x | Real.exp x < min 1 (A.edge/4)}
    ContDiffOn ℝ ∞ (mixedAngularReference A c) s ∧
    (∀ {f : ℝ → ℝ} (hf : MixedLogTest f), ContDiffOn ℝ ∞ (mixedAngularVariation A c hf) s) ∧
    ∀ k : ℕ, ∀ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {f : ℝ → ℝ} (hf : MixedLogTest f),
      (∀ i ≤ k, ∀ y, ‖iteratedDeriv i f y‖ ≤ B) →
      ∀ x ∈ s, ∀ i ≤ k, ‖iteratedDeriv i (mixedAngularReference A c) x‖ ≤ C ∧
        ‖iteratedDeriv i (mixedAngularVariation A c hf) x‖ ≤ C := by
  have hs := isOpen_angularChart A
  have hRef := (angularLogColumn_jet A c hCharge mixedLogTest_zero).contDiffOn hs
  have hDelta {f : ℝ → ℝ} (hf : MixedLogTest f) :=
    ((angularLogColumn_jet A c hCharge hf).contDiffOn hs).sub hRef
  refine ⟨?_,?_,?_⟩
  · exact (show ContDiffOn ℝ ∞ (fun x => Real.exp (-1*x)) (angularChart A) by fun_prop).smul hRef
  · intro f hf
    exact (show ContDiffOn ℝ ∞ (fun x => Real.exp (-(5/2)*x)) (angularChart A) by fun_prop).smul
      (hDelta hf)
  intro k B hB
  obtain ⟨L,hL,h⟩ := angularLogColumn_bounds A c hCharge k hB
  refine ⟨4^k * L,by positivity,?_⟩
  intro f hf hfB x hx i hi
  have hscale {F : ℝ → Column} (hF : ContDiffOn ℝ ∞ F (angularChart A)) {u : ℝ}
      (hu : |u| + 1 ≤ 4) (hJet : ∀ j ≤ i, ‖iteratedDeriv j F x‖ ≤ L * Real.exp (u*x)) :
      ‖iteratedDeriv i (fun y => Real.exp (-u*y) • F y) x‖ ≤ 4^k * L := by
    refine (norm_iteratedDeriv_exp_smul_on hs (hF.of_le (by simp : (i : WithTop ℕ∞) ≤ ∞))
      hx (-u) hJet).trans ?_
    rw [abs_neg,neg_mul,mul_mul_mul_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hu i).trans
      (pow_le_pow_right₀ (by norm_num) hi)) hL
  constructor
  · exact hscale hRef (u := 1) (by norm_num) (fun j hj => by
      simpa only [one_mul] using (h hf hfB x hx j (hj.trans hi)).1)
  · exact hscale (hDelta hf) (u := 5/2) (by norm_num) (fun j hj =>
      (h hf hfB x hx j (hj.trans hi)).2)

end QG.Scalar.Scattering
