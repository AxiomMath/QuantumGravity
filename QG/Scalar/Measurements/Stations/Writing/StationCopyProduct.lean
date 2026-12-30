import QG.Scalar.Measurements.Stations.Writing.StationCopySeparate
import QG.Scalar.Measurements.Stations.Writing.StationCopySlice

/-! Vacuum compression of an ordered product over distinct field copies. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι α : Type}
    {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)] {K Y : Hilbert}

theorem StationCopies.product (P : StationCopies x Z) (R : Split x.H K Y)
    (row : α → ι) (hr : Function.Injective row) (l : List α) (hl : l.Nodup)
    (A : α → Op Y) (B : Op K) :
    stationVacuum x R (sandwich
      (l.map (fun i => ((P.own (row i)).install R).left.pull (A i))).prod (R.right.pull B)) =
    l.foldl (fun T i => stationVacuum x R (sandwich (A i) (R.right.pull T))) B := by
  let lift (i : α) : Op Y := ((P.own (row i)).install R).left.pull (A i)
  change stationVacuum x R (sandwich (l.map lift).prod (R.right.pull B)) = _
  induction l using List.reverseRecOn with
  | nil =>
    apply operatorDiag
    intro z
    simp only [List.map_nil, List.prod_nil, List.foldl_nil, stationVacuum, sandwichEntry,
      one_apply_eq_self]
    change ⟪R.pair x.o z, R.right.pull B (R.pair x.o z)⟫_ℂ = ⟪z, B z⟫_ℂ
    rw [R.second, R.inner, inner_self_eq_norm_sq_to_K, Cutoffs.vacuumNorm x.D]
    simp
  | append_singleton l i ih =>
    let C := P.own (row i)
    let D := (l.map lift).prod
    have hi : i ∉ l := fun hi => List.disjoint_left.mp hl.disjoint hi (by simp)
    have hD (X : Op x.H) : Commute D (R.left.pull (C.J.left.pull X)) := by
      apply Commute.list_prod_left
      intro E hE
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hE
      exact P.separate R (i := row i) (j := row j) (fun h => hi ((hr h).symm ▸ hj)) (A j) X
    have hAdj (X : Op x.H) : Commute D.adjoint (R.left.pull (C.J.left.pull X)) := by
      have h := hD X.adjoint
      rw [pullAdjoint C.J.left.toOperation, pullAdjoint R.left.toOperation] at h
      simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
        using h.star_star
    have hB (X : Op x.H) :
        Commute (sandwich D (R.right.pull B)) (R.left.pull (C.J.left.pull X)) := by
      change Commute (D.adjoint * (R.right.pull B * D)) _
      exact (hAdj X).mul_left ((Records.split_commute R _ B).symm.mul_left (hD X))
    have hFactor :
        sandwich (D * lift i) (R.right.pull B) =
          sandwich (lift i) (sandwich D (R.right.pull B)) := by
      apply operatorDiag
      intro v
      simp only [sandwichEntry, mul_apply_eq_comp]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hFactor, C.step R (A i) _ hB, ih hl.of_append_left]

end QG.Scalar.Measurements.Stations
