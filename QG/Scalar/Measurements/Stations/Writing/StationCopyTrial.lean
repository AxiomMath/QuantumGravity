import QG.Scalar.Measurements.Stations.Writing.StationCopyPairWords
import QG.Scalar.Measurements.Stations.Writing.StationCopyPilot

/-! The conditional product at one full record, before normalization. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {α : Type}
    {Z : α ⊕ Fin 6 → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)] {K Y : Hilbert}

/-- Reads can already depend on the entire pilot result. All commands on
one data band have the same field, including the initial write. -/
def StationCopies.trialWord (P : StationCopies x Z) (R : Split x.H K Y)
    (l : List α) (m : List (Fin 6)) (D W : α → Op Y) (A : Fin 6 → Op x.H) : Op Y :=
  (l.map (fun i => ((P.own (.inl i)).install R).left.pull (D i))).prod *
    (m.map (fun i => R.left.pull ((P.own (.inr i)).J.left.pull (A i)))).prod *
    (l.map (fun i => ((P.own (.inl i)).install R).left.pull (W i))).prod

/-- On entangled equipment, the raw pilot probability multiplies the
fold of the per-band read-after-write channels. -/
theorem StationCopies.trial (P : StationCopies x Z) (R : Split x.H K Y)
    (l : List α) (hl : l.Nodup) (m : List (Fin 6)) (hm : m.Nodup)
    (D W : α → Op Y) (A : Fin 6 → Op x.H) (E : Op K)
    (h : ∀ i j, i ≠ j → StationEquipmentApart R (D i) (W j)) :
    stationVacuum x R (sandwich (P.trialWord R l m D W A) (R.right.pull E)) =
      (m.map (fun i => ‖A i x.o‖^2)).prod •
        l.foldl (fun T i => stationVacuum x R (sandwich (D i * W i) (R.right.pull T))) E := by
  let data (F : α → Op Y) :=
    (l.map (fun i => ((P.own (.inl i)).install R).left.pull (F i))).prod
  let U := (m.map (fun i => R.left.pull ((P.own (.inr i)).J.left.pull (A i)))).prod
  let B := data (fun i => D i * W i)
  have sep (F : α → Op Y) (i : Fin 6) (X : Op x.H) :
      Commute (data F) (R.left.pull ((P.own (.inr i)).J.left.pull X)) := by
    apply Commute.list_prod_left
    intro T hT
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hT
    exact P.separate R (i := .inr i) (j := .inl j) (by simp) (F j) X
  have hw : Commute U (data W) := by
    apply Commute.list_prod_left
    intro T hT
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hT
    exact (sep W i (A i)).symm
  have hPair : data D * data W = B :=
    P.pairWords R Sum.inl Sum.inl_injective l hl D W h
  have hTrial : P.trialWord R l m D W A = B * U := by
    change data D * U * data W = _
    rw [mul_assoc, hw.eq, ← mul_assoc, hPair]
  have hComm (i : Fin 6) (_ : i ∈ m) (X : Op x.H) :
      Commute (sandwich B (R.right.pull E)) (R.left.pull ((P.own (.inr i)).J.left.pull X)) := by
    have hAdj : Commute B.adjoint (R.left.pull ((P.own (.inr i)).J.left.pull X)) := by
      have hx := sep (fun j => D j * W j) i X.adjoint
      rw [pullAdjoint (P.own (.inr i)).J.left.toOperation, pullAdjoint R.left.toOperation] at hx
      simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
        using hx.star_star
    change Commute (B.adjoint * (R.right.pull E * B)) _
    exact hAdj.mul_left ((Records.split_commute R _ E).symm.mul_left (sep _ i X))
  have hFactor : sandwich (B * U) (R.right.pull E) =
      sandwich U (sandwich B (R.right.pull E)) := by
    apply operatorDiag
    intro v
    simp only [sandwichEntry, mul_apply_eq_comp]
  rw [hTrial, hFactor]
  refine (P.pilot R Sum.inr Sum.inr_injective m hm A _ hComm).trans ?_
  exact congrArg (fun T : Op K => (m.map (fun i => ‖A i x.o‖^2)).prod • T)
    (P.product R Sum.inl Sum.inl_injective l hl (fun i => D i * W i) E)

end QG.Scalar.Measurements.Stations
