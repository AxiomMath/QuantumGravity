import QG.Scalar.Scattering.Collision.Angular.MixedAngularNormalizedJets
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustmentRealization

/-! A normalized logarithmic Picard update on the exact product angular
measure. The variable profile at the incident mass suffices for the
isolated reading, while the crossing retains the full physical profile. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private angularLogColumn mixedLogTest_zero
  from QG.Scalar.Scattering.Collision.Angular.MixedAngularNormalizedJets
open private physicalRestCentre physicalRestCentre_massParameter
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private physicalRestLogCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative

local notation "Column" => Lp ℂ 2 (angularPhase.prod angularPhase)

private theorem mixedLogWeight_exp (x : ℝ) :
    mixedProfileWeight ⟨Real.exp x,Real.exp_pos x⟩ = Real.exp (3/2*x) := by
  simp only [mixedProfileWeight,Real.exp_mul,mul_comm (3/2 : ℝ) x]

variable (A : CollisionData) (c : Constants)

private theorem angularLogColumn_normalized {f : ℝ → ℝ} (hf : MixedLogTest f) (x : ℝ) :
    Real.exp (-1*x) • angularLogColumn A c hf x =
      fixedTotalIsolatedMixedDeflection A c (mixedLogLift f)
        (mixedLogLift_continuousOn hf.smooth.continuous) (physicalRestLogCentre c x) := by
  rw [fixedTotalIsolatedMixedDeflection,physicalRestLogCentre,
    fixedTotalMixedRestCentre_massParameter,neg_one_mul,Real.exp_neg]
  rfl

theorem mixedAngularReference_norm_sq (x : ℝ) :
    ‖mixedAngularReference A c x‖^2 =
      deflection (orderedExponential c A (Real.exp x)) (Real.exp x) := by
  rw [mixedAngularReference,angularLogColumn_normalized]
  have hzero : mixedLogLift 0 = 0 := by funext t; simp [mixedLogLift]
  have he := fixedTotalIsolatedMixedDeflection_congr_at_mass A c (mixedLogLift 0) 0
    (mixedLogLift_continuousOn mixedLogTest_zero.smooth.continuous) (by fun_prop)
    (physicalRestLogCentre c x) (congrFun hzero _)
  rw [he]
  exact fixedTotalIsolatedMixedDeflection_zero A c _ (Real.exp_pos x)

/-- Only the value at the incident log mass is used at the angular ends. -/
theorem mixedAdjustmentIsolated_eq_reference_add {T : ℝ} (r : MixedAdjustmentTrial T)
    {f : ℝ → ℝ} (hf : MixedLogTest f) (x : ℝ) (he : mixedAdjustmentLogProfile r x = f x) :
    mixedAdjustmentIsolated A c r ⟨Real.exp x,Real.exp_pos x⟩ =
      mixedAngularReference A c x + Real.exp (3/2*x) • mixedAngularVariation A c hf x := by
  have hm : mixedAdjustmentProfile r (Real.exp x) = mixedLogLift f (Real.exp x) := by
    rw [← mixedLogLift_eq,mixedLogLift_exp,mixedLogLift_exp,he]
  rw [mixedAngularReference,mixedAngularVariation,smul_smul,← Real.exp_add,
    show (3/2:ℝ)*x + -(5/2)*x = -1*x by ring,smul_sub,add_sub_cancel,
    angularLogColumn_normalized]
  exact fixedTotalIsolatedMixedDeflection_congr_at_mass A c _ _ _ _ _
    (by rw [physicalRestCentre_massParameter]; exact hm)

private theorem normalized_norm_difference {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ) :
    (‖u+t • v‖^2 - ‖u‖^2) / (κ*t) = κ⁻¹ * ⟪u+u+t • v,v⟫_ℝ := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.le,
    inner_add_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Normalize the combined increment before forming the squared norm.
This preserves interference between both angular columns. -/
def mixedLogUpdate {f : ℝ → ℝ} (hf : MixedLogTest f) (U : ℝ → Column) (x : ℝ) : ℝ :=
  let F := mixedAngularReference A c x
  let D := mixedAngularVariation A c hf x + U x
  f x - (physicalMixedAdjustmentSlope A)⁻¹ * ⟪F + F + Real.exp (3/2*x) • D, D⟫_ℝ

/-- Identification on both actual trials and the local Taylor substitution.
The middle group and correction are the ones from the chosen Picard step. -/
theorem RealizedMixedPicard.log_update {A : CollisionData} {c : Constants} {T : ℝ}
    (P : RealizedMixedPicard A c T) (r : MixedAdjustmentTrial T)
    {f : ℝ → ℝ} (hf : MixedLogTest f) (U : ℝ → Column) (x : ℝ)
    (he : mixedAdjustmentLogProfile r x = f x)
    (hU : Real.exp (3/2*x) • U x = mixedAdjustmentCorrection A c
      (fun q t => P.group q (physicalRestCentre c t)) r ⟨Real.exp x,Real.exp_pos x⟩) :
    mixedAdjustmentLogProfile (P.step r) x = mixedLogUpdate A c hf U x := by
  let t : PositiveMassParameter := ⟨Real.exp x,Real.exp_pos x⟩
  let G : MixedAdjustmentGroups c T := fun q t => P.group q (physicalRestCentre c t)
  let F := mixedAngularReference A c x
  let D := mixedAngularVariation A c hf x + U x
  have hDef : mixedAdjustmentIsolatedDefect A c r t + mixedAdjustmentCoupledDefect A c G r t =
      ‖F + Real.exp (3/2*x) • D‖^2 - ‖F‖^2 := by
    have hsum : mixedAdjustmentIsolated A c r t + mixedAdjustmentCorrection A c G r t =
        F + Real.exp (3/2*x) • D := by
      rw [show mixedAdjustmentIsolated A c r t = _ from
        mixedAdjustmentIsolated_eq_reference_add A c r hf x he, ← hU,add_assoc,← smul_add]
    rw [mixedAdjustmentIsolatedDefect,mixedAdjustmentCoupledDefect,hsum,
      show ‖F‖^2 = _ from mixedAngularReference_norm_sq A c x]
    change _ - deflection (orderedExponential c A (Real.exp x)) (Real.exp x) + _ = _
    ring
  change (P.step r).val t = _
  rw [P.update r t,hDef,show mixedProfileWeight t = _ from mixedLogWeight_exp x,
    show r.val t = f x from he]
  exact congrArg (f x - ·) (normalized_norm_difference F D (Real.exp_pos (3/2*x))
    (physicalMixedAdjustmentSlope_pos A))

end QG.Scalar.Scattering
