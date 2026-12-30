import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionAnnularSpectators
import QG.Scalar.Fields.Transfers.MovingHardSpectatorCarrier

/-! Compress the measured Cartesian coefficient to the exact ordered
soft and hard lists. The compression uses the original spin and momentum
measures and has no dependence on the two unchanged occupations. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering
open private trialLpReindex from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private trialLpValueReindex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
open private hardSpinSplit hardUnitSpin hardScalarSpin from QG.Scalar.Fields.Transfers.MovingHardSpectatorCarrier

private def collisionOrderedPattern (V : Set Space3) (h r : ℝ) (p b : ℕ) : Set (Shell (p+b)) :=
  (trialAnnularAppend p b).symm ⁻¹'
    (trialLegSet V p ×ˢ trialLegSet (movingOrderedWait_softBand h r)ᶜ b)

/-- The exact ordered support in the original scalar Cartesian sector. -/
def movingOrderedWait_collisionActiveEvent (V : Set Space3) (h r : ℝ) (p b : ℕ) :
    Set (Modes (p+b)) :=
  Prod.fst ⁻¹' collisionOrderedPattern V h r p b

theorem movingOrderedWait_collisionActiveEvent_measurable {V : Set Space3} (hV : MeasurableSet V)
    (h r : ℝ) (p b : ℕ) :
    MeasurableSet (movingOrderedWait_collisionActiveEvent V h r p b) :=
  measurable_fst ((trialAnnularAppend p b).symm.measurable
    ((trialLegSet_measurable hV p).prod
      (trialLegSet_measurable (movingOrderedWait_softBand_measurable h r).compl b)))

private theorem collisionActiveAppend_measure (hV : MeasurableSet V) (h r : ℝ) (p b : ℕ) :
    MeasurePreserving (trialAnnularAppend p b) (collisionActiveMeasure V h r p b)
      (volume.restrict (collisionOrderedPattern V h r p b)) := by
  let e := trialAnnularAppend p b
  have he : MeasurePreserving e volume volume := by
    convert fin_append_volume_preserving (V := Space3) p b using 1
    funext z
    exact trialAnnularAppend_apply p b z
  have hM : MeasurableSet (collisionOrderedPattern V h r p b) :=
    e.symm.measurable ((trialLegSet_measurable hV p).prod
      (trialLegSet_measurable (movingOrderedWait_softBand_measurable h r).compl b))
  have hRestrict := he.restrict_preimage hM
  have hp : e ⁻¹' collisionOrderedPattern V h r p b =
      trialLegSet V p ×ˢ trialLegSet (movingOrderedWait_softBand h r)ᶜ b := by
    ext z
    change e.symm (e z) ∈ (trialLegSet V p ×ˢ trialLegSet (movingOrderedWait_softBand h r)ᶜ b) ↔
      z ∈ (trialLegSet V p ×ˢ trialLegSet (movingOrderedWait_softBand h r)ᶜ b)
    rw [e.symm_apply_apply]
  rw [hp] at hRestrict
  unfold collisionActiveMeasure
  rw [Measure.prod_restrict]
  exact hRestrict

private def collisionProductRestricted (V : Set Space3) (h r : ℝ) (p b : ℕ) :
    Measure (Modes (p+b)) :=
  (volume.restrict (collisionOrderedPattern V h r p b)).prod count

private theorem collisionProductRestricted_eq (V : Set Space3) (h r : ℝ) (p b : ℕ) :
    collisionProductRestricted V h r p b =
      (dm (p+b)).restrict (movingOrderedWait_collisionActiveEvent V h r p b) := by
  unfold dm collisionProductRestricted movingOrderedWait_collisionActiveEvent
  rw [show (Prod.fst : Modes (p+b) → Shell (p+b)) ⁻¹' collisionOrderedPattern V h r p b =
    collisionOrderedPattern V h r p b ×ˢ univ by ext; simp,
    ← Measure.prod_restrict, Measure.restrict_univ]

private def collisionRestrictedMeasureChart (V : Set Space3) (h r : ℝ) (p b : ℕ) :
    Lp ℂ 2 ((dm (p+b)).restrict (movingOrderedWait_collisionActiveEvent V h r p b)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (collisionProductRestricted V h r p b) :=
  trialLpReindex (MeasurableEquiv.refl _)
    ⟨measurable_id, Measure.map_id.trans (collisionProductRestricted_eq V h r p b)⟩

/-- The active coefficient sees the same physical modes as the
unrestricted scalar Cartesian matrix element. -/
def movingOrderedWait_collisionActiveChart (hV : MeasurableSet V) (h r : ℝ) (p b : ℕ) :
    CollisionActiveL2 V h r p b ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((dm (p+b)).restrict (movingOrderedWait_collisionActiveEvent V h r p b)) :=
  let μ : Measure (Shell (p+b)) := volume.restrict (collisionOrderedPattern V h r p b)
  (trialLpValueReindex _ (hardSpinSplit p b).symm).trans
    (((trialLpReindex (trialAnnularAppend p b) (collisionActiveAppend_measure hV h r p b)).symm.trans
      (trialLpValueReindex μ (hardUnitSpin (p+b)))).trans
      ((trialSpinFlattenEquiv μ).trans
        ((trialLpValueReindex (collisionProductRestricted V h r p b) hardScalarSpin).trans
          (collisionRestrictedMeasureChart V h r p b).symm)))

private def collisionActiveRestriction (hV : MeasurableSet V) (h r : ℝ) (p b : ℕ) :
    Lp ℂ 2 (dm (p+b)) →L[ℂ] CollisionActiveL2 V h r p b :=
  (movingOrderedWait_collisionActiveChart hV h r p b).symm.toLinearIsometry.toContinuousLinearMap.comp
    (LpToLpRestrictCLM _ _ ℂ _ 2 (movingOrderedWait_collisionActiveEvent V h r p b))

private theorem collisionActiveRestriction_norm (hV : MeasurableSet V) (h r : ℝ) (p b : ℕ) :
    ‖collisionActiveRestriction hV h r p b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖(movingOrderedWait_collisionActiveChart hV h r p b).symm
    (LpToLpRestrictCLM _ _ ℂ _ 2 (movingOrderedWait_collisionActiveEvent V h r p b) u)‖ ≤ 1 * ‖u‖
  rw [LinearIsometryEquiv.norm_map, one_mul]
  exact norm_Lp_toLp_restrict_le _ _

/-- The exact row with both physical band restrictions, prior to the
fixed-degree Wick factors. -/
def movingOrderedWait_collisionActiveCompress (hV : MeasurableSet V) (h r : ℝ) {p b q a : ℕ}
    (T : Lp ℂ 2 (dm (p+b)) →L[ℂ] Lp ℂ 2 (dm (q+a))) :
    CollisionActiveL2 V h r p b →L[ℂ] CollisionActiveL2 V h r q a :=
  (collisionActiveRestriction hV h r q a).comp (T.comp (collisionActiveRestriction hV h r p b).adjoint)

theorem movingOrderedWait_collisionActiveCompress_norm (hV : MeasurableSet V) (h r : ℝ) {p b q a : ℕ}
    (T : Lp ℂ 2 (dm (p+b)) →L[ℂ] Lp ℂ 2 (dm (q+a))) :
    ‖movingOrderedWait_collisionActiveCompress hV h r T‖ ≤ ‖T‖ := by
  let R := collisionActiveRestriction hV h r q a
  let S := collisionActiveRestriction hV h r p b
  have hR : ‖R‖ ≤ 1 := collisionActiveRestriction_norm hV h r q a
  have hS : ‖S.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact collisionActiveRestriction_norm hV h r p b
  calc
    ‖R.comp (T.comp S.adjoint)‖ ≤ ‖R‖ * (‖T‖ * ‖S.adjoint‖) :=
      (R.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (T.opNorm_comp_le _) (norm_nonneg _))
    _ ≤ 1 * (‖T‖ * 1) := by gcongr
    _ = ‖T‖ := by rw [one_mul, mul_one]

theorem movingOrderedWait_collisionActiveCompress_adjoint (hV : MeasurableSet V) (h r : ℝ) {p b q a : ℕ}
    (T : Lp ℂ 2 (dm (p+b)) →L[ℂ] Lp ℂ 2 (dm (q+a))) :
    (movingOrderedWait_collisionActiveCompress hV h r T).adjoint =
      movingOrderedWait_collisionActiveCompress hV h r T.adjoint := by
  simp only [movingOrderedWait_collisionActiveCompress, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

theorem movingOrderedWait_collisionActiveCompress_tendsto {α : Type*} {L : Filter α}
    (hV : MeasurableSet V) (h r : ℝ) {p b q a : ℕ}
    (T : α → Lp ℂ 2 (dm (p+b)) →L[ℂ] Lp ℂ 2 (dm (q+a)))
    (hT : ∀ u, Tendsto (fun t => T t u) L (𝓝 0))
    (u : CollisionActiveL2 V h r p b) :
    Tendsto (fun t => movingOrderedWait_collisionActiveCompress hV h r (T t) u) L (𝓝 0) := by
  let R := collisionActiveRestriction hV h r q a
  have h := (R.continuous.tendsto 0).comp (hT ((collisionActiveRestriction hV h r p b).adjoint u))
  simpa only [movingOrderedWait_collisionActiveCompress, ContinuousLinearMap.comp_apply,
    Function.comp_def, map_zero, R] using h

end QG.Scalar.Fields
