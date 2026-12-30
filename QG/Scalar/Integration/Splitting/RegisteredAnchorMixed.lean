import QG.Scalar.Integration.Splitting.RegisteredGroupLegs
import QG.Scalar.Fields.Occupation.OccupiedMixedRow

/-! The labelled mixed anchor conserves the active spatial total and the spectator list. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields Fields.OccupiedSandwich
open ContinuousLinearMap
open private SplitPlane splitMeasure incidentMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private mixedPullback mixedPullback_ae mixedPullback_qmp
  cubicMixedInJoin cubicMixedInJoin_measurable cubicMixedInJoin_map_le
  cubicMixedOutJoin cubicMixedOutJoin_measurable cubicMixedOutJoin_map_le
  from QG.Scalar.Fields.Occupation.OccupiedMixedColumns
open private cubicMixedSplitter cubicMixedKernel cubicMixedKernel_measurable
  cubicMixedMajorant_memLp cubicMixedKernel_le from QG.Scalar.Fields.Occupation.OccupiedMixedRow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem anchorMixed_event (c : Constants) {m : ℕ} (a : Spins 3)
    (B : Set Space3) (S : Set (Modes m)) (p : SplitPlane × Modes m) :
    cubicMixedInJoin (a 2) (p.1.1 + p.1.2, p.2) ∈ groupLegEvent c 1 B S ↔
      cubicMixedOutJoin ![a 0, a 1] p ∈ groupLegEvent c 2 B S := by
  let u : Modes 1 := (fun _ => p.1.1 + p.1.2, fun _ => a 2)
  let v : Modes 2 := (![p.1.1, p.1.2], ![a 0, a 1])
  change join u p.2 ∈ _ ↔ join v p.2 ∈ _
  rw [groupLegEvent_join, groupLegEvent_join]
  have hTotal : groupSpatialTotal c u = groupSpatialTotal c v := by
    simp [u, v, groupSpatialTotal, freeTotal_space, Fin.sum_univ_two, smul_add]
  rw [hTotal]

/-- The literal mixed spin block is the physical compression of a labelled row
intertwining every active spatial cut and spectator event. -/
theorem anchor_mixed_cuts {H : Hilbert} {h : ℝ} (F : Fock H h) (c : Constants)
    (cut : ShearCut) (j m : ℕ) (a : Spins 3) :
    ∃ T : Lp ℂ 2 (dm (1 + m)) →L[ℂ] Lp ℂ 2 (dm (2 + m)),
      GroupLegCuts c T ∧ cubicMixedSpinBlock F c cut j m a = hardFockCollision F T := by
  let P := mixedPullback (cubicMixedInJoin_measurable (m := m) (a 2))
    (cubicMixedInJoin_map_le (a 2))
  let Q := mixedPullback (cubicMixedOutJoin_measurable (m := m) ![a 0, a 1])
    (cubicMixedOutJoin_map_le ![a 0, a 1])
  let I := (mixedRemovalFactor 1 m : ℂ) • P
  let O := (mixedRemovalFactor 2 m : ℂ) • Q
  let K := cubicMixedSplitter c cut j m a
  let T := O.adjoint.comp (K.comp I)
  have hReadIn (u : Lp ℂ 2 (dm (1 + m))) : ⇑(I u) =ᵐ[incidentMeasure (dm m)]
      fun p => (mixedRemovalFactor 1 m : ℂ) * u (cubicMixedInJoin (a 2) p) := by
    filter_upwards [Lp.coeFn_smul (mixedRemovalFactor 1 m : ℂ) (P u),
      mixedPullback_ae _ _ u] with p hI hP
    change ((mixedRemovalFactor 1 m : ℂ) • P u) p = _
    rw [hI, Pi.smul_apply]
    exact congrArg ((mixedRemovalFactor 1 m : ℂ) * ·) hP
  have hReadOut (v : Lp ℂ 2 (dm (2 + m))) : ⇑(O v) =ᵐ[splitMeasure (dm m)]
      fun p => (mixedRemovalFactor 2 m : ℂ) * v (cubicMixedOutJoin ![a 0, a 1] p) := by
    filter_upwards [Lp.coeFn_smul (mixedRemovalFactor 2 m : ℂ) (Q v),
      mixedPullback_ae _ _ v] with p hO hQ
    change ((mixedRemovalFactor 2 m : ℂ) • Q v) p = _
    rw [hO, Pi.smul_apply]
    exact congrArg ((mixedRemovalFactor 2 m : ℂ) * ·) hQ
  have hReadRow (u : Lp ℂ 2 (dm (1 + m))) : ⇑(K (I u)) =ᵐ[splitMeasure (dm m)] fun p =>
      cubicMixedKernel c cut j m a p *
        ((mixedRemovalFactor 1 m : ℂ) * u (cubicMixedInJoin (a 2) (p.1.1 + p.1.2, p.2))) := by
    filter_upwards [rareReturn_splitBlock_ae (dm m) (cubicMixedKernel_measurable c cut j m a)
      (cubicMixedMajorant_memLp c cut) (cubicMixedKernel_le c cut j m a) (I u),
      (splitIncident_quasiPreserving (dm m)).ae_eq_comp (hReadIn u)] with p hK hI
    exact hK.trans (congrArg (cubicMixedKernel c cut j m a p * ·) hI)
  refine ⟨T, ?_, ?_⟩
  · intro B S hB hS u
    let hIn := groupLegEvent_measurable c 1 hB hS
    let hOut := groupLegEvent_measurable c 2 hB hS
    apply ext_inner_left ℂ
    intro v
    change ⟪v, O.adjoint (K (I (hardModeCut hIn u)))⟫_ℂ =
      ⟪v, hardModeCut hOut (O.adjoint (K (I u)))⟫_ℂ
    rw [adjoint_inner_right, ← (hardModeCut hOut).adjoint_inner_left,
      isSelfAdjoint_iff'.mp (hardModeCut_selfAdjoint hOut), adjoint_inner_right, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    have hCutIn := (splitIncident_quasiPreserving (dm m)).ae_eq_comp
      ((mixedPullback_qmp (cubicMixedInJoin_measurable (a 2)) (cubicMixedInJoin_map_le (a 2))).ae_eq_comp
        (hardModeCut_ae hIn u))
    have hCutOut := (mixedPullback_qmp (cubicMixedOutJoin_measurable ![a 0, a 1])
      (cubicMixedOutJoin_map_le ![a 0, a 1])).ae_eq_comp (hardModeCut_ae hOut v)
    filter_upwards [hReadRow (hardModeCut hIn u), hReadRow u, hReadOut v,
      hReadOut (hardModeCut hOut v), hCutIn, hCutOut] with p hL hR hv hvCut huEvent hvEvent
    change hardModeCut hIn u (cubicMixedInJoin (a 2) (p.1.1 + p.1.2, p.2)) =
      (groupLegEvent c 1 B S).indicator u (cubicMixedInJoin (a 2) (p.1.1 + p.1.2, p.2)) at huEvent
    change hardModeCut hOut v (cubicMixedOutJoin ![a 0, a 1] p) =
      (groupLegEvent c 2 B S).indicator v (cubicMixedOutJoin ![a 0, a 1] p) at hvEvent
    rw [hL, hR, hv, hvCut, huEvent, hvEvent]
    have hp := anchorMixed_event c a B S p
    by_cases hin : cubicMixedInJoin (a 2) (p.1.1 + p.1.2, p.2) ∈ groupLegEvent c 1 B S
    · rw [indicator_of_mem hin, indicator_of_mem (hp.mp hin)]
    · rw [indicator_of_notMem hin, indicator_of_notMem (mt hp.mpr hin),
        mul_zero, mul_zero, mul_zero, inner_zero_left, inner_zero_right]
  · change (O.comp (hardFockColumn F (2 + m))).adjoint.comp
        (K.comp (I.comp (hardFockColumn F (1 + m)))) = hardFockCollision F T
    simp only [T, hardFockCollision, adjoint_comp, comp_assoc]

end QG.Scalar.Integration.RegisteredSplitting
