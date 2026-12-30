import QG.Scalar.Integration.Splitting.RegisteredAnchorCreation
import QG.Scalar.Integration.Splitting.RegisteredGroupLegs

/-! The regrouped creation term preserves the designated active momentum
and the entire list of spectators. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields OccupiedSandwich
open private permModes permModes_apply from QG.Boson.Removal
open private cubicJoin_preserving cubicProductTerm from QG.Scalar.Fields.Occupation.OccupiedCubicTransfer
open private anchorTailPerm anchorCastModes_join_assoc from QG.Scalar.Integration.Splitting.RegisteredAnchorRelabel
open private anchorHeadPerm anchorCreationAssoc anchorCreationSwap anchorCreationInput
  anchorCreationInput_qmp anchorCreationOutput anchorCreationOutput_preserving anchorCreationRow from
  QG.Scalar.Integration.Splitting.RegisteredAnchorCreation

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem anchor_creation_event {m : ℕ} (c : Constants) (j : Fin (1+m)) (a b : Component)
    (B : Set Space3) (S : Set (Modes m)) (p : CubicProduct (1+m)) :
    anchorCreationInput j a b p ∈ groupLegEvent c 1 B S ↔
      anchorCreationOutput m p ∈ groupLegEvent c 4 B S := by
  obtain ⟨q, r⟩ := p
  obtain ⟨⟨v, w⟩, hr⟩ := (joinEquiv 1 m).surjective r
  rw [joinEquiv_apply] at hr
  subst r
  let head := (0 : Fin 1).castAdd m
  let σ := anchorHeadPerm j
  let x := anchorCreationInput j a b (q, join v w)
  let v' : Modes 1 := (fun _ => v.1 0 + cubicDefect q, fun i => x.2 (i.castAdd m))
  have hj : σ head = j := Equiv.swap_apply_left _ _
  have hinv (i : Fin (1+m)) : σ (σ i) = i := Equiv.swap_apply_self _ _ i
  have hindex (i : Fin (1+m)) : σ i = j ↔ i = head := by
    rw [← hj]
    exact σ.injective.eq_iff
  have hMom (i : Fin (1+m)) : x.1 i = (join v w).1 i +
      if i = head then cubicDefect q else 0 := by
    have he : (anchorCreationSwap j (q, join v w)).2.1 (σ i) = (join v w).1 i := by
      change (permModes σ (join v w)).1 (σ i) = _
      rw [permModes_apply]
      exact congrArg (join v w).1 (hinv i)
    change (permModes σ (cubicIncoming j a b (anchorCreationSwap j (q, join v w)))).1 i = _
    rw [permModes_apply]
    change (anchorCreationSwap j (q, join v w)).2.1 (σ i) +
      (if σ i = j then cubicDefect q else 0) = _
    simp only [he, hindex]
  have hSpectator (i : Fin m) : i.natAdd 1 ≠ head := by
    intro h
    have hv : 1 + (i : ℕ) = 0 := congrArg Fin.val h
    omega
  have hSpin (i : Fin (1+m)) (hi : i ≠ head) : x.2 i = (join v w).2 i := by
    have hs : σ i ≠ j := mt (hindex i).mp hi
    change (permModes σ (cubicIncoming j a b (anchorCreationSwap j (q, join v w)))).2 i = _
    rw [permModes_apply]
    change (if σ i = j then Equiv.swap a b else Equiv.refl Component)
      ((permModes σ (join v w)).2 (σ i)) = _
    rw [ite_eq_right hs, Equiv.refl_apply, permModes_apply]
    exact congrArg (join v w).2 (hinv i)
  have hIn : x = join v' w := by
    apply Prod.ext
    · funext i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · have h0 : l = 0 := Subsingleton.elim _ _
        subst l
        rw [hMom, show (0 : Fin 1).castAdd m = head from rfl, ite_eq_left rfl]
        simp only [Removal.join, head, v', Fin.append_left]
      · rw [hMom, ite_eq_right (hSpectator l)]
        simp only [Removal.join, Fin.append_right, add_zero]
    · funext i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp only [Removal.join, Fin.append_left, v']
      · rw [hSpin _ (hSpectator l)]
        simp only [Removal.join, Fin.append_right]
  have hOut : anchorCreationOutput m (q, join v w) = join (join q v) w := by
    simpa only [anchorCreationOutput, joinEquiv_apply, anchorCreationAssoc] using
      anchorCastModes_join_assoc q v w
  have hSpace : groupSpatialTotal c v' = groupSpatialTotal c (join q v) := by
    simp only [groupSpatialTotal, freeTotal_space, Removal.join, v', Fin.sum_univ_one, Fin.sum_univ_add,
      Fin.append_left, Fin.append_right, cubicDefect, smul_add, Finset.smul_sum]
    rw [add_comm]
  change x ∈ groupLegEvent c 1 B S ↔ _
  rw [hIn, hOut, groupLegEvent_join, groupLegEvent_join, hSpace]

theorem anchor_creation_cuts {H : Hilbert} {h : ℝ} (F : Fock H h) (c : Constants)
    {m : ℕ} {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3)) {Λ : ℝ} (hΛ : 0 < Λ)
    (η : ℝ) (ξ : Fin 3) (j : Fin (1+m)) (a b : Component) :
    let e := joinEquiv 3 (1+m)
    let U := Lp.compMeasurePreservingₗᵢ ℂ e.symm ((cubicJoin_preserving (1+m)).symm e)
    ∃ T : Lp ℂ 2 (dm (1+m)) →L[ℂ] Lp ℂ 2 (dm (4+m)), GroupLegCuts c T ∧
      hardFockCollision F (U.toContinuousLinearMap.comp (cubicProductTerm hK hΛ η ξ j a b)) =
        hardFockCollision F T := by
  intro e U
  let T := anchorCreationRow hK hΛ η ξ j a b
  refine ⟨T, ?_, ?_⟩
  · intro B S hB hS u
    let Q := hardModeCut (groupLegEvent_measurable c 1 hB hS)
    let R := hardModeCut (groupLegEvent_measurable c 4 hB hS)
    have hPres := anchorCreationOutput_preserving m
    change T (Q u) = R (T u)
    apply Lp.ext
    let P (z : Modes (4+m)) := T (Q u) z = R (T u) z
    have hMeas : MeasurableSet {z | P z} :=
      measurableSet_eq_fun (Lp.stronglyMeasurable (T (Q u))).measurable
        (Lp.stronglyMeasurable (R (T u))).measurable
    change ∀ᵐ z ∂dm (4+m), P z
    rw [← hPres.map_eq]
    apply (ae_map_iff hPres.measurable.aemeasurable hMeas).mpr
    filter_upwards [anchor_creation_read hK hΛ η ξ j a b (Q u),
      anchor_creation_read hK hΛ η ξ j a b u,
      (anchorCreationInput_qmp j a b).ae (hardModeCut_ae (groupLegEvent_measurable c 1 hB hS) u),
      hPres.quasiMeasurePreserving.ae (hardModeCut_ae (groupLegEvent_measurable c 4 hB hS) (T u))]
      with p hL hR hIn hOut
    change T (Q u) (anchorCreationOutput m p) = R (T u) (anchorCreationOutput m p)
    rw [hL, hOut, hIn]
    have hEvent := anchor_creation_event c j a b B S p
    by_cases hp : anchorCreationOutput m p ∈ groupLegEvent c 4 B S
    · rw [indicator_of_mem hp, indicator_of_mem (hEvent.mpr hp), hR]
    · rw [indicator_of_notMem hp, indicator_of_notMem (mt hEvent.mp hp), mul_zero, mul_zero]
  · exact anchor_relabel_collision F (anchorCreationAssoc m) (anchorHeadPerm j)
      (anchorTailPerm 3 (anchorHeadPerm j)) (U.toContinuousLinearMap.comp (cubicProductTerm hK hΛ η ξ j a b))

end QG.Scalar.Integration.RegisteredSplitting
