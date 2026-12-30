import QG.Scalar.Measurements.Stations.Writing.StationCopyProduct

/-! Unnormalized pilot weights in the vacuum compression of a commuting data observable. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι α : Type}
    {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)] {K Y : Hilbert}

theorem StationCopies.pilot (P : StationCopies x Z) (R : Split x.H K Y)
    (row : α → ι) (hr : Function.Injective row) (l : List α) (hl : l.Nodup)
    (A : α → Op x.H) (B : Op Y)
    (hB : ∀ i ∈ l, ∀ X, Commute B (R.left.pull ((P.own (row i)).J.left.pull X))) :
    stationVacuum x R (sandwich
      (l.map (fun i => R.left.pull ((P.own (row i)).J.left.pull (A i)))).prod B) =
    (l.map (fun i => ‖A i x.o‖^2)).prod • stationVacuum x R B := by
  let lift (i : α) : Op Y := ((P.own (row i)).install R).left.pull (R.left.pull (A i))
  have hLift : (fun i => R.left.pull ((P.own (row i)).J.left.pull (A i))) = lift :=
    funext fun i => ((P.own (row i)).field R (A i)).symm
  have hSingle (F : Op x.H) (T : Op K) :
      stationVacuum x R (sandwich (R.left.pull F) (R.right.pull T)) = ‖F x.o‖^2 • T := by
    apply operatorDiag
    intro z
    simp only [stationVacuum, sandwichEntry]
    change ⟪R.left.pull F (R.pair x.o z), R.right.pull T (R.left.pull F (R.pair x.o z))⟫_ℂ =
      ⟪z, ‖F x.o‖^2 • T z⟫_ℂ
    rw [R.first, R.second, R.inner, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.coe_smul, inner_smul_right, Complex.ofReal_pow]
  rw [hLift]
  induction l using List.reverseRecOn with
  | nil =>
    apply operatorDiag
    intro z
    simp only [List.map_nil, List.prod_nil, one_smul, stationVacuum, sandwichEntry,
      one_apply_eq_self]
  | append_singleton l i ih =>
    let C := P.own (row i)
    let D := (l.map lift).prod
    have hi : i ∉ l := fun hi => List.disjoint_left.mp hl.disjoint hi (by simp)
    have hD (X : Op x.H) : Commute D (R.left.pull (C.J.left.pull X)) := by
      apply Commute.list_prod_left
      intro E hE
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hE
      exact P.separate R (i := row i) (j := row j) (fun h => hi ((hr h).symm ▸ hj))
        (R.left.pull (A j)) X
    have hAdj (X : Op x.H) : Commute D.adjoint (R.left.pull (C.J.left.pull X)) := by
      have h := hD X.adjoint
      rw [pullAdjoint C.J.left.toOperation, pullAdjoint R.left.toOperation] at h
      simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
        using h.star_star
    have hRest (X : Op x.H) :
        Commute (sandwich D B) (R.left.pull (C.J.left.pull X)) := by
      change Commute (D.adjoint * (B * D)) _
      exact (hAdj X).mul_left ((hB i (by simp) X).mul_left (hD X))
    have hFactor : sandwich (D * lift i) B = sandwich (lift i) (sandwich D B) := by
      apply operatorDiag
      intro v
      simp only [sandwichEntry, mul_apply_eq_comp]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [hFactor, C.step R (R.left.pull (A i)) _ hRest, hSingle,
      ih hl.of_append_left (fun j hj => hB j (List.mem_append_left _ hj)), smul_smul,
      mul_comm (‖A i x.o‖^2)]

end QG.Scalar.Measurements.Stations
