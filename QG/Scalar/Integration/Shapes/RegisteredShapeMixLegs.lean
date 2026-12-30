import QG.Scalar.Integration.Shapes.RegisteredShapeNewLeg

/-! Cancellation of a common change of orientation basis in the original
travelling column. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw hiding travelling
open QG.ScalarModel.Null (Harmonics)
open QG.Canonical.BH.IdleLaw (Feed Opening travelling)
open QG.Scalar.Microscopic.PhysicalMountedLegActions (oldLeg newLeg JoinAction CombineAction)
open QG.Scalar.Records (swapLegs)
open QG.Witness (pairWith)
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

set_option autoImplicit false

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

private theorem orientation_sum {n : ℕ} (R : Unitary (Dits n) (Dits n)) (i k : Fin n) :
    (∑ j : Fin n, conj ⟪ket i, R (ket j)⟫_ℂ * ⟪ket k, R (ket j)⟫_ℂ) =
      if i = k then 1 else 0 := by
  have hMove (a j : Fin n) :
      ⟪ket a, R (ket j)⟫_ℂ = ⟪R.symm (ket a), ket j⟫_ℂ := by
    simpa only [R.apply_symm_apply] using R.inner_map_map (R.symm (ket a)) (ket j)
  simp_rw [hMove, inner_conj_symm]
  calc
    _ = ⟪R.symm (ket k), R.symm (ket i)⟫_ℂ := by
      simpa only [ket, mul_comm] using
        (EuclideanSpace.basisFun (Fin n) ℂ).sum_inner_mul_inner (R.symm (ket k)) (R.symm (ket i))
    _ = if i = k then 1 else 0 := by
      rw [R.symm.inner_map_map, ket, ket, (EuclideanSpace.basisFun (Fin n) ℂ).inner_eq_ite]
      by_cases h : k = i
      · simp [h]
      · simp [h, Ne.symm h]

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {P : OriginalWalk x H F s}

/-- Join the original moving leg with each supplied post-flight old section. -/
def travelling (G : Entry P) (E : OriginalWalk.Exit P) (v : Fin P.orient → x.H.E)
    (g : Mat3) (e : QG.Canonical.PartnerFrame.Signs) (z : Slot)
    (l : Option P.partnerFrame.Index) (q : Four) : x.H.E :=
  let t := q.1 - opens s
  ∑ j, P.join.mix t (P.join.joint.pair (v j) (OriginalWalk.newLeg G E z g e q l j))

/-- A unitary orientation change in the joined legs cancels against its
conjugate, leaving the mixing of the partner coordinates. -/
theorem travelling_of_mixed_legs {ι : Type} [Fintype ι]
    (G : Entry P) (E : OriginalWalk.Exit P)
    (U : Unitary x.H x.H) (R : Unitary (Dits P.orient) (Dits P.orient))
    {q q' : Four} (hAge : q.1 = q'.1)
    (hJoin : CombineAction P.join U (q.1 - opens s))
    (z : Slot) (g g' : Mat3) (e e' : QG.Canonical.PartnerFrame.Signs) (v v' : Fin P.orient → x.H.E)
    (l : Option P.partnerFrame.Index) (l' : ι → Option P.partnerFrame.Index) (α : ι → ℂ)
    (hOld : ∀ j, v j =
      ∑ i, conj ⟪ket i, R (ket j)⟫_ℂ • U (v' i))
    (hNew : ∀ j, OriginalWalk.newLeg G E z g e q l j =
      ∑ k, ⟪ket k, R (ket j)⟫_ℂ • (∑ i, α i • U (OriginalWalk.newLeg G E z g' e' q' (l' i) k))) :
    OriginalWalk.travelling G E v g e z l q = ∑ i, α i • U (OriginalWalk.travelling G E v' g' e' z (l' i) q') := by
  let A (j i : Fin P.orient) : ℂ := ⟪ket i, R (ket j)⟫_ℂ
  let u (j : Fin P.orient) := U (v' j)
  let n (j : Fin P.orient) := ∑ i, α i • U (OriginalWalk.newLeg G E z g' e' q' (l' i) j)
  let D := P.join.joint
  let M := P.join.mix (q.1 - opens s)
  let joined (a b : x.H.E) := M (D.pair a b)
  have hExpand (j : Fin P.orient) :
      joined (∑ i, conj (A j i) • u i) (∑ k, A j k • n k) =
        ∑ i, ∑ k, (conj (A j i) * A j k) • joined (u i) (n k) := by
    change M (pairWith D (∑ k, A j k • n k) (∑ i, conj (A j i) • u i)) = _
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    change conj (A j i) • M (pairWith (swapLegs D) (u i) (∑ k, A j k • n k)) = _
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rfl
  have hCancel : (∑ j, ∑ i, ∑ k, (conj (A j i) * A j k) • joined (u i) (n k)) =
      ∑ i, joined (u i) (n i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, A, orientation_sum, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hJoinSum (j : Fin P.orient) :
      joined (u j) (n j) =
        ∑ i, α i • U (P.join.mix (q'.1 - opens s)
          (D.pair (v' j) (OriginalWalk.newLeg G E z g' e' q' (l' i) j))) := by
    change M (pairWith (swapLegs D) (u j) (∑ i, α i • U (OriginalWalk.newLeg G E z g' e' q' (l' i) j))) = _
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    change α i • P.join.mix (q.1 - opens s)
      (D.pair (U (v' j)) (U (OriginalWalk.newLeg G E z g' e' q' (l' i) j))) = _
    rw [hJoin, hAge]
  change (∑ j, joined (v j) (OriginalWalk.newLeg G E z g e q l j)) =
    ∑ i, α i • U (∑ j, P.join.mix (q'.1 - opens s)
      (D.pair (v' j) (OriginalWalk.newLeg G E z g' e' q' (l' i) j)))
  change (∀ j, v j = ∑ i, conj (A j i) • u i) at hOld
  change (∀ j, OriginalWalk.newLeg G E z g e q l j = ∑ k, A j k • n k) at hNew
  simp_rw [hOld, hNew, hExpand]
  rw [hCancel]
  simp_rw [hJoinSum, map_sum, Finset.smul_sum]
  exact Finset.sum_comm

/-- A single partner coordinate can carry a scalar while the same unitary
orientation change cancels on the two legs. -/
theorem travelling_of_mixed_single_leg (G : Entry P) (E : OriginalWalk.Exit P)
    (U : Unitary x.H x.H) (R : Unitary (Dits P.orient) (Dits P.orient))
    {q q' : Four} (hAge : q.1 = q'.1)
    (hJoin : CombineAction P.join U (q.1 - opens s))
    (z : Slot) (g g' : Mat3) (e e' : QG.Canonical.PartnerFrame.Signs) (v v' : Fin P.orient → x.H.E)
    (l l' : Option P.partnerFrame.Index) (α : ℂ)
    (hOld : ∀ j, v j =
      ∑ i, conj ⟪ket i, R (ket j)⟫_ℂ • U (v' i))
    (hNew : ∀ j, OriginalWalk.newLeg G E z g e q l j =
      ∑ k, ⟪ket k, R (ket j)⟫_ℂ • (α • U (OriginalWalk.newLeg G E z g' e' q' l' k))) :
    OriginalWalk.travelling G E v g e z l q = α • U (OriginalWalk.travelling G E v' g' e' z l' q') := by
  simpa using travelling_of_mixed_legs (ι := Unit) G E U R hAge hJoin z g g' e e' v v' l
    (fun _ => l') (fun _ => α) hOld (by simpa using hNew)

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b} (G : Feed p P)

theorem travelling_of_mixed_legs {ι : Type} [Fintype ι]
    (U : Unitary x.H x.H) (R : Unitary (Dits P.orient) (Dits P.orient))
    {q q' : Four} (hAge : q.1 = q'.1)
    (hJoin : JoinAction (P := P) U (q.1 - opens s))
    (z : Slot) (g g' : Mat3) (e e' : QG.Canonical.PartnerFrame.Signs) (v v' : x.H.E)
    (l : Option P.partnerFrame.Index) (l' : ι → Option P.partnerFrame.Index) (α : ι → ℂ)
    (hOld : ∀ j, oldLeg G v q j =
      ∑ i, conj ⟪ket i, R (ket j)⟫_ℂ • U (oldLeg G v' q' i))
    (hNew : ∀ j, newLeg G z g e q l j =
      ∑ k, ⟪ket k, R (ket j)⟫_ℂ • (∑ i, α i • U (newLeg G z g' e' q' (l' i) k))) :
    travelling G v g e z l q = ∑ i, α i • U (travelling G v' g' e' z (l' i) q') :=
  OriginalWalk.travelling_of_mixed_legs (OriginalWalk.ofFeed G) (OriginalWalk.ofExit G.E)
    U R hAge hJoin z g g' e e' (oldLeg G v q) (oldLeg G v' q') l l' α hOld hNew

theorem travelling_of_mixed_single_leg
    (U : Unitary x.H x.H) (R : Unitary (Dits P.orient) (Dits P.orient))
    {q q' : Four} (hAge : q.1 = q'.1)
    (hJoin : JoinAction (P := P) U (q.1 - opens s))
    (z : Slot) (g g' : Mat3) (e e' : QG.Canonical.PartnerFrame.Signs) (v v' : x.H.E)
    (l l' : Option P.partnerFrame.Index) (α : ℂ)
    (hOld : ∀ j, oldLeg G v q j =
      ∑ i, conj ⟪ket i, R (ket j)⟫_ℂ • U (oldLeg G v' q' i))
    (hNew : ∀ j, newLeg G z g e q l j =
      ∑ k, ⟪ket k, R (ket j)⟫_ℂ • (α • U (newLeg G z g' e' q' l' k))) :
    travelling G v g e z l q = α • U (travelling G v' g' e' z l' q') :=
  OriginalWalk.travelling_of_mixed_single_leg (OriginalWalk.ofFeed G) (OriginalWalk.ofExit G.E)
    U R hAge hJoin z g g' e e' (oldLeg G v q) (oldLeg G v' q') l l' α hOld hNew

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
