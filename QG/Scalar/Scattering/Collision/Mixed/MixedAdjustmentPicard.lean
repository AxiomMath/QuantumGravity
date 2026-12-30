import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionSupport
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-! The continuous adjustment is a contraction in the weighted supremum norm. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal

namespace QG.Scalar.Scattering
open ScalarModel

abbrev PositiveMassParameter := ↥(Ioi (0 : ℝ))

private abbrev BoundedMassFunction := PositiveMassParameter →ᵇ ℝ

private def mixedTrialBall (T : ℝ) : Set BoundedMassFunction :=
  {r | ‖r‖ ≤ 1 ∧ ∀ t : PositiveMassParameter, T ≤ t.val → r t = 0}

/-- Unit weighted profile ball, with exact zero above the prescribed ceiling. -/
abbrev MixedAdjustmentTrial (T : ℝ) := ↥(mixedTrialBall T)

instance (T : ℝ) : Zero (MixedAdjustmentTrial T) := ⟨⟨0, by simp [mixedTrialBall]⟩⟩
instance (T : ℝ) : Nonempty (MixedAdjustmentTrial T) := ⟨0⟩

private theorem isClosed_mixedTrialBall (T : ℝ) : IsClosed (mixedTrialBall T) := by
  let S : Set BoundedMassFunction := ⋂ t : PositiveMassParameter, ⋂ (_ : T ≤ t.val), {r | r t = 0}
  have hS : IsClosed S := isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (continuous_eval_const t) continuous_const
  have hB : IsClosed {r : BoundedMassFunction | ‖r‖ ≤ 1} :=
    isClosed_le continuous_norm continuous_const
  convert hB.inter hS using 1
  ext r
  simp [mixedTrialBall, S]

private instance (T : ℝ) : CompleteSpace (MixedAdjustmentTrial T) :=
  (isClosed_mixedTrialBall T).isComplete.completeSpace_coe

def mixedProfileWeight (t : PositiveMassParameter) : ℝ := t.val ^ (3/2 : ℝ)

private theorem mixedProfileWeight_pos (t : PositiveMassParameter) : 0 < mixedProfileWeight t :=
  Real.rpow_pos_of_pos t.property _

/-- Recover the physical profile from its normalized values, with zero on
nonpositive arguments. Every positive active submass uses this same function. -/
def mixedAdjustmentProfile {T : ℝ} (r : MixedAdjustmentTrial T) (t : ℝ) : ℝ :=
  if ht : 0 < t then mixedProfileWeight ⟨t, ht⟩ * r.val ⟨t, ht⟩ else 0

theorem mixedAdjustmentProfile_pos {T : ℝ} (r : MixedAdjustmentTrial T) (t : PositiveMassParameter) :
    mixedAdjustmentProfile r t.val = mixedProfileWeight t * r.val t := by
  exact dite_eq_left (show 0 < t.val from t.property)

theorem continuousOn_mixedAdjustmentProfile {T : ℝ} (r : MixedAdjustmentTrial T) :
    ContinuousOn (mixedAdjustmentProfile r) (Ioi 0) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  simp only [Set.domRestrict_def, mixedAdjustmentProfile_pos]
  exact (continuous_subtype_val.rpow_const fun t => Or.inl t.property.ne').mul r.val.continuous

theorem measurable_mixedAdjustmentProfile {T : ℝ} (r : MixedAdjustmentTrial T) :
    Measurable (mixedAdjustmentProfile r) := by
  have he : (Ioi (0 : ℝ)).piecewise (mixedAdjustmentProfile r) (fun _ => 0) =
      mixedAdjustmentProfile r := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · exact Set.piecewise_eq_of_mem _ _ _ ht
    · rw [Set.piecewise_eq_of_notMem _ _ _ ht]
      exact (dite_eq_right (show ¬ 0 < t from ht) : mixedAdjustmentProfile r t = 0).symm
  rw [← he]
  exact (continuousOn_mixedAdjustmentProfile r).measurable_piecewise continuousOn_const
    measurableSet_Ioi

theorem mixedAdjustmentProfile_zero_above {T : ℝ} (r : MixedAdjustmentTrial T) {t : ℝ} (ht : T ≤ t) :
    mixedAdjustmentProfile r t = 0 := by
  by_cases hp : 0 < t
  · rw [mixedAdjustmentProfile_pos r ⟨t, hp⟩, r.property.2 ⟨t, hp⟩ ht, mul_zero]
  · exact dite_eq_right hp

theorem mixedAdjustmentProfile_sub_le {T : ℝ} (r s : MixedAdjustmentTrial T)
    (t : PositiveMassParameter) :
    |mixedAdjustmentProfile r t - mixedAdjustmentProfile s t| ≤ dist r s * mixedProfileWeight t := by
  rw [mixedAdjustmentProfile_pos, mixedAdjustmentProfile_pos, ← mul_sub,
    abs_mul, abs_of_pos (mixedProfileWeight_pos t), mul_comm, ← Real.norm_eq_abs]
  change ‖(r.val-s.val) t‖ * mixedProfileWeight t ≤ dist r.val s.val * mixedProfileWeight t
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_right ((r.val-s.val).norm_coe_le_norm t) (mixedProfileWeight_pos t).le

private def mixedAdjustmentUpdate {T : ℝ}
    (D : MixedAdjustmentTrial T → PositiveMassParameter → ℝ) (κ : ℝ)
    (r : MixedAdjustmentTrial T) (t : PositiveMassParameter) : ℝ :=
  r.val t - D r t / (κ * mixedProfileWeight t)

/-- Realize the normalized Picard update on the closed supported ball.
Its fixed points are exactly the zeros of the measured defect. -/
theorem exists_mixedAdjustmentTrial_picard {T κ : ℝ} (hκ : 0 < κ)
    (I E : MixedAdjustmentTrial T → PositiveMassParameter → ℝ)
    (hcont : ∀ r, Continuous (fun t => I r t + E r t))
    (hsupport : ∀ r t, T ≤ t.val → I r t + E r t = 0)
    (hzero : ∀ t, |I 0 t + E 0 t| ≤ (κ * mixedProfileWeight t) / 2)
    (hslope : ∀ r s t, |I r t - I s t - κ *
      (mixedAdjustmentProfile r t - mixedAdjustmentProfile s t)| ≤
        (κ * mixedProfileWeight t) / 4 * dist r s)
    (hcorrection : ∀ r s t, |E r t - E s t| ≤ (κ * mixedProfileWeight t) / 4 * dist r s) :
    ∃ Φ : MixedAdjustmentTrial T → MixedAdjustmentTrial T,
      ContractingWith (1/2 : ℝ≥0) Φ ∧
      (∀ r t, (Φ r).val t = r.val t - (I r t + E r t) / (κ * mixedProfileWeight t)) ∧
      (∀ r, Function.IsFixedPt Φ r ↔ ∀ t, I r t + E r t = 0) := by
  let D (r : MixedAdjustmentTrial T) (t : PositiveMassParameter) := I r t + E r t
  let U := mixedAdjustmentUpdate D κ
  have hdist (r s : MixedAdjustmentTrial T) (t : PositiveMassParameter) :
      ‖U r t - U s t‖ ≤ (1/2 : ℝ) * dist r s := by
    let w := mixedProfileWeight t
    have hw : 0 < κ * w := mul_pos hκ (mixedProfileWeight_pos t)
    rw [Real.norm_eq_abs]
    have he : U r t - U s t =
        -((I r t - I s t - κ * (mixedAdjustmentProfile r t - mixedAdjustmentProfile s t)) +
          (E r t - E s t)) / (κ * w) := by
      rw [mixedAdjustmentProfile_pos, mixedAdjustmentProfile_pos]
      dsimp only [U, mixedAdjustmentUpdate, D, w]
      have hw' := mixedProfileWeight_pos t
      field_simp [hκ.ne', hw'.ne']
      ring
    rw [he, abs_div, abs_neg, abs_of_pos hw, div_le_iff₀ hw]
    exact (abs_add_le _ _).trans ((add_le_add (hslope r s t) (hcorrection r s t)).trans_eq (by
      dsimp only [w]
      ring))
  have hUzero (t : PositiveMassParameter) : ‖U 0 t‖ ≤ 1/2 := by
    change ‖0 - D 0 t / (κ * mixedProfileWeight t)‖ ≤ _
    have hw := mul_pos hκ (mixedProfileWeight_pos t)
    rw [zero_sub, norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos hw, div_le_iff₀ hw]
    convert hzero t using 1
    ring
  have hbound (r : MixedAdjustmentTrial T) (t : PositiveMassParameter) : ‖U r t‖ ≤ 1 := by
    have hr : dist r 0 ≤ 1 := by
      change dist r.val (0 : BoundedMassFunction) ≤ 1
      rw [dist_zero_right]
      exact r.property.1
    calc
      _ ≤ ‖U r t - U 0 t‖ + ‖U 0 t‖ := norm_le_norm_sub_add _ _
      _ ≤ (1/2 : ℝ) * dist r 0 + 1/2 := add_le_add (hdist r 0 t) (hUzero t)
      _ ≤ 1 := by linarith
  have hUcont (r : MixedAdjustmentTrial T) : Continuous (U r) :=
    r.val.continuous.sub ((hcont r).div
      (continuous_const.mul (continuous_subtype_val.rpow_const fun t => Or.inl t.property.ne'))
      fun t => (mul_pos hκ (mixedProfileWeight_pos t)).ne')
  let F (r : MixedAdjustmentTrial T) : MixedAdjustmentTrial T := ⟨
    BoundedContinuousFunction.ofNormedAddCommGroup (U r) (hUcont r) 1 (hbound r),
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hUcont r) zero_le_one (hbound r),
    fun t ht => by
      change U r t = 0
      rw [show U r t = r.val t - D r t / (κ * mixedProfileWeight t) from rfl,
        r.property.2 t ht, show D r t = 0 from hsupport r t ht, zero_div, sub_zero]⟩
  have hF : ContractingWith (1/2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun r s => ?_⟩
    change dist (F r).val (F s).val ≤ (1/2 : ℝ) * dist r s
    exact (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => by
      rw [dist_eq_norm]
      exact hdist r s t
  have hfp (r : MixedAdjustmentTrial T) : Function.IsFixedPt F r ↔ ∀ t, D r t = 0 := by
    constructor
    · intro hr t
      have he : U r t = r.val t := congrArg (fun q : MixedAdjustmentTrial T => q.val t) hr
      change r.val t - D r t / (κ * mixedProfileWeight t) = r.val t at he
      have : D r t / (κ * mixedProfileWeight t) = 0 := by linarith
      exact (div_eq_zero_iff.mp this).resolve_right (mul_pos hκ (mixedProfileWeight_pos t)).ne'
    · intro hr
      apply Subtype.ext
      ext t
      change r.val t - D r t / (κ * mixedProfileWeight t) = r.val t
      rw [hr, zero_div, sub_zero]
  exact ⟨F, hF, fun _ _ => rfl, hfp⟩

/-- Solve the prescribed measured adjustment equation on the supported
weighted ball. The isolated linear slope and coupled remainder enter separately. -/
theorem existsUnique_mixedAdjustmentTrial {T κ : ℝ} (hκ : 0 < κ)
    (I E : MixedAdjustmentTrial T → PositiveMassParameter → ℝ)
    (hcont : ∀ r, Continuous (fun t => I r t + E r t))
    (hsupport : ∀ r t, T ≤ t.val → I r t + E r t = 0)
    (hzero : ∀ t, |I 0 t + E 0 t| ≤ (κ * mixedProfileWeight t) / 2)
    (hslope : ∀ r s t, |I r t - I s t - κ *
      (mixedAdjustmentProfile r t - mixedAdjustmentProfile s t)| ≤
        (κ * mixedProfileWeight t) / 4 * dist r s)
    (hcorrection : ∀ r s t, |E r t - E s t| ≤ (κ * mixedProfileWeight t) / 4 * dist r s) :
    ∃! r : MixedAdjustmentTrial T, ∀ t, I r t + E r t = 0 := by
  obtain ⟨Φ, hΦ, _, hFixed⟩ := exists_mixedAdjustmentTrial_picard hκ I E hcont hsupport
    hzero hslope hcorrection
  exact ⟨hΦ.fixedPoint, (hFixed _).mp hΦ.fixedPoint_isFixedPt,
    fun r hr => hΦ.fixedPoint_unique ((hFixed r).mpr hr)⟩

end QG.Scalar.Scattering
