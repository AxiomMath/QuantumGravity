import QG.Scalar.Measurements.Stations.Writing.StationCopyEvolution
import QG.Scalar.Measurements.Stations.Writing.StationJointProduct
import QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart
import QG.Scalar.Measurements.Stations.Writing.StationBankInvariantEvolution
import QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

/-! Conjugation of copy insertions by the installed product of the actual evolutions. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2000000

open private skewODE_unique from QG.Scalar.Fields.Reconstruction.StrongSourceODE
open private stationLeft_mul stationPull_commute from
  QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

private theorem stationAppliedSolution_commute {Y : Hilbert} {G : ℝ → Op Y}
    {a : ℝ} {U : ℝ → Unitary Y Y} (hg : ∀ s, (G s).adjoint = -G s)
    (hu : StationSolution G a U) {Q : Op Y} (hQ : ∀ s, Commute (G s) Q) (t : ℝ) :
    Commute (unitaryOp (U t)) Q := by
  apply ContinuousLinearMap.ext
  intro v
  change U t (Q v) = Q (U t v)
  have hDerivative (s : ℝ) :
      HasDerivAt (fun r => Q (U r v)) (G s (Q (U s v))) s := by
    have hSwap : G s (Q (U s v)) = Q (G s (U s v)) :=
      DFunLike.congr_fun (hQ s).eq _
    rw [hSwap]
    exact (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hu.2 s v)
  exact congrFun (skewODE_unique hg (fun s => hu.2 s (Q v)) hDerivative
    (by rw [hu.1, hu.1])) t

private theorem stationAppliedInstalledSolution {Y K : Hilbert} (J : Split Y K Y)
    {G : ℝ → Op Y} {M a : ℝ} (hb : ∀ s, ‖G s‖ ≤ M)
    {U : ℝ → Unitary Y Y} (hu : StationSolution G a U) :
    StationSolution (fun s => J.left.pull (G s)) a (fun s => stationPrefixIdleLift J (U s)) := by
  constructor
  · intro v
    have hInitial : unitaryOp (U a) = 1 := ContinuousLinearMap.ext hu.1
    have hLift : unitaryOp (stationPrefixIdleLift J (U a)) = 1 := by
      rw [stationPrefixIdleLift_op, hInitial, J.left.total]
    exact DFunLike.congr_fun hLift v
  · exact (stationCopyDerivative J U G ((norm_nonneg _).trans (hb a)) hb hu.2).2

private theorem stationAppliedInstalledInsertion_commute {c : Constants} {x : Realized c}
    {K Y : Hilbert} {ι : Type} {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
    (P : StationCopies x Z) (R : Split x.H K Y) {i j : ι} (hij : i ≠ j)
    (G : ℝ → Op Y) (M a : ℝ) (hg : ∀ s, (G s).adjoint = -G s) (hb : ∀ s, ‖G s‖ ≤ M)
    (U : ℝ → Unitary Y Y) (hu : StationSolution G a U)
    (A : Op Y) (hA : ∀ s, StationEquipmentApart R (G s) A) (t : ℝ) :
    Commute (((P.own i).install R).left.pull (unitaryOp (U t)))
      (((P.own j).install R).left.pull A) := by
  let J := (P.own i).install R
  let F (s : ℝ) := J.left.pull (G s)
  have hSkew (s : ℝ) : (F s).adjoint = -F s :=
    (pullAdjoint J.left.toOperation _).symm.trans (by rw [hg, map_neg])
  have hOff (s : ℝ) : Commute (F s) (((P.own j).install R).left.pull A) :=
    P.independent R hij (G s) A (hA s)
  simpa only [stationPrefixIdleLift_op, J] using
    stationAppliedSolution_commute hSkew (stationAppliedInstalledSolution J hb hu) hOff t

theorem StationCopies.insertions {c : Constants} {x : Realized c} {K Y : Hilbert}
    {ι α : Type} [Fintype α] {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
    (P : StationCopies x Z) (R : Split x.H K Y) (row : α → ι) (hr : Function.Injective row)
    (G : α → ℝ → Op Y) (M : α → ℝ) (a : ℝ)
    (ha : ∀ i s, (G i s).adjoint = -G i s) (hb : ∀ i s, ‖G i s‖ ≤ M i)
    (hp : ∀ i j, i ≠ j → ∀ s t, StationEquipmentApart R (G i s) (G j t))
    (U : α → ℝ → Unitary Y Y) (hu : ∀ i, StationSolution (G i) a (U i))
    (A : α → Op Y) (hA : ∀ i j, i ≠ j → ∀ s, StationEquipmentApart R (G i s) (A j))
    (t : ℝ) :
    let V := fun i => ((P.own (row i)).install R).left.pull (unitaryOp (U i t))
    let B := stationCopyDrive R (P.own ∘ row) A
    (∀ i j, i ≠ j → Commute (V i) (V j)) ∧
    ∃ W : Unitary Y Y, unitaryOp W = (Finset.univ.toList.map V).prod ∧
      pullOp W B = stationCopyDrive R (P.own ∘ row) (fun i => pullOp (U i t) (A i)) := by
  intro V B
  let J (i : α) := (P.own (row i)).install R
  let F (i : α) (s : ℝ) := (J i).left.pull (G i s)
  let installed (i : α) (s : ℝ) := stationPrefixIdleLift (J i) (U i s)
  let insertion (i : α) := (J i).left.pull (A i)
  have hLift (i : α) (s : ℝ) : unitaryOp (installed i s) = (J i).left.pull (unitaryOp (U i s)) :=
    stationPrefixIdleLift_op (J i) (U i s)
  have hSkew (i : α) (s : ℝ) : (F i s).adjoint = -F i s :=
    (pullAdjoint (J i).left.toOperation _).symm.trans (by rw [ha, map_neg])
  have hInstalled (i : α) : StationSolution (F i) a (installed i) :=
    stationAppliedInstalledSolution (J i) (hb i) (hu i)
  have hFactors (i j : α) (hij : i ≠ j) : Commute (V i) (V j) := by
    have hOff (s : ℝ) : Commute (F i s) (unitaryOp (installed j t)) := by
      rw [hLift]
      exact (stationAppliedInstalledInsertion_commute P R (fun h => hij (hr h).symm)
        (G j) (M j) a (ha j) (hb j) (U j) (hu j) (G i s) (fun r => hp j i hij.symm r s) t).symm
    simpa only [hLift] using stationAppliedSolution_commute (hSkew i) (hInstalled i) hOff t
  have hOffInsertion (i j : α) (hij : i ≠ j) : Commute (V i) (insertion j) :=
    stationAppliedInstalledInsertion_commute P R (fun h => hij (hr h))
      (G i) (M i) a (ha i) (hb i) (U i) (hu i) (A j) (hA i j hij) t
  have hPullLift (i : α) :
      pullOp (installed i t) (insertion i) = (J i).left.pull (pullOp (U i t) (A i)) := by
    have hInv : unitaryOp (installed i t).symm = (J i).left.pull (unitaryOp (U i t).symm) := by
      have hAdjoint (W : Unitary Y Y) : (unitaryOp W).adjoint = unitaryOp W.symm :=
        W.adjoint_eq_symm
      rw [← hAdjoint, hLift, ← pullAdjoint (J i).left.toOperation, hAdjoint]
    simp only [pullOp, hInv, hLift, insertion, stationLeft_mul]
  let word (l : List α) : Unitary Y Y :=
    l.foldr (fun i tail => tail.trans (installed i t)) (LinearIsometryEquiv.refl ℂ _)
  have hWord (l : List α) : unitaryOp (word l) = (l.map V).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change unitaryOp (installed i t) * unitaryOp (word l) = V i * (l.map V).prod
      rw [hLift, ih]
  have hInvariant (l : List α) (C : Op Y) (hC : ∀ j ∈ l, Commute (V j) C) :
      pullOp (word l) C = C := by
    apply stationPullOp_of_commutes
    rw [hWord]
    apply Commute.list_prod_right
    intro T hT
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hT
    exact (hC j hj).symm
  have hSingle (l : List α) (hl : l.Nodup) (i : α) (hi : i ∈ l) :
      pullOp (word l) (insertion i) = pullOp (installed i t) (insertion i) := by
    induction l with
    | nil => exact False.elim (List.not_mem_nil hi)
    | cons j l ih =>
      obtain ⟨hj, hNodup⟩ := List.nodup_cons.mp hl
      have hNested : pullOp (word (j :: l)) (insertion i) =
          pullOp (word l) (pullOp (installed j t) (insertion i)) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hNested]
      rcases List.mem_cons.mp hi with h | hi
      · subst j
        apply hInvariant
        intro k hk
        have hki : k ≠ i := fun h => hj (h ▸ hk)
        have h := stationPull_commute (installed i t) (hOffInsertion k i hki)
        have hCommute : Commute (V k) (unitaryOp (installed i t)) := by
          rw [hLift]
          exact hFactors k i hki
        rwa [stationPullOp_of_commutes hCommute] at h
      · have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
        have hCommute : Commute (insertion i) (unitaryOp (installed j t)) := by
          rw [hLift]
          exact (hOffInsertion j i hji).symm
        rw [stationPullOp_of_commutes hCommute, ih hNodup hi]
  let l := (Finset.univ : Finset α).toList
  refine ⟨hFactors, word l, hWord l, ?_⟩
  calc
    pullOp (word l) B = ∑ i, pullOp (word l) (insertion i) := by
      change pullOp (word l) (∑ i, insertion i) = _
      simp only [← rotationPull, map_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hSingle l (Finset.nodup_toList _) i (by simp [l])).trans (hPullLift i)

end QG.Scalar.Measurements.Stations
