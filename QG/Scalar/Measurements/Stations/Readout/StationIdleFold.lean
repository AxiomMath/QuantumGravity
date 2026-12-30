import QG.Scalar.Measurements.Stations.Readout.StationIdleCompare
import QG.Scalar.Measurements.Stations.Writing.StationCopySlice
import QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

/-! Vacuum slices and their finite folds preserve both idle module actions. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness
open QG.Scalar.Records (swapLegs)
open private slice_left slice_right from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {H I K Y : Hilbert}

private def idleBimodule (J : Split H I K) (F : Op K →L[ℂ] Op K) : Prop :=
  (∀ E A, F (J.right.pull E * A) = J.right.pull E * F A) ∧
  (∀ E A, F (A * J.right.pull E) = F A * J.right.pull E)

private def idleVacuumStep (R : Split x.H K Y) (D : Op Y) : Op K →L[ℂ] Op K :=
  (sandwich (pairWith (swapLegs R) x.o)).comp ((sandwich D).comp R.right.pull)

private theorem idleVacuumStep_apply (R : Split x.H K Y) (D : Op Y) (E : Op K) :
    idleVacuumStep R D E = stationVacuum x R (sandwich D (R.right.pull E)) :=
  rfl

private theorem idleVacuumStep_bimodule (R : Split x.H K Y) (J : Split H I K) (D : Op Y)
    (hD : ∀ E, Commute D (R.right.pull (J.right.pull E))) :
    idleBimodule J (idleVacuumStep R D) := by
  have hMul (P Q : Op K) : R.right.pull P * R.right.pull Q = R.right.pull (P * Q) :=
    stationLeft_mul (swapLegs R) P Q
  constructor
  · intro E F
    have hAdj : Commute D.adjoint (R.right.pull (J.right.pull E)) := by
      have h := commute_star_star.mpr (hD E.adjoint)
      simpa only [ContinuousLinearMap.star_eq_adjoint, ← pullAdjoint R.right.toOperation,
        ← pullAdjoint J.right.toOperation, ContinuousLinearMap.adjoint_adjoint] using h
    have hSand : sandwich D (R.right.pull (J.right.pull E * F)) =
        R.right.pull (J.right.pull E) * sandwich D (R.right.pull F) := by
      rw [← hMul]
      change D.adjoint * ((R.right.pull (J.right.pull E) * R.right.pull F) * D) =
        R.right.pull (J.right.pull E) * (D.adjoint * (R.right.pull F * D))
      rw [mul_assoc (R.right.pull (J.right.pull E)), hAdj.left_comm]
    rw [idleVacuumStep_apply, hSand, idleVacuumStep_apply]
    exact slice_left (swapLegs R) (sandwich D (R.right.pull F)) (J.right.pull E) x.o x.o
  · intro E F
    have hSand : sandwich D (R.right.pull (F * J.right.pull E)) =
        sandwich D (R.right.pull F) * R.right.pull (J.right.pull E) := by
      rw [← hMul]
      change D.adjoint * ((R.right.pull F * R.right.pull (J.right.pull E)) * D) =
        (D.adjoint * (R.right.pull F * D)) * R.right.pull (J.right.pull E)
      rw [(hD E).symm.right_comm, ← mul_assoc]
    rw [idleVacuumStep_apply, hSand, idleVacuumStep_apply]
    exact slice_right (swapLegs R) (sandwich D (R.right.pull F)) (J.right.pull E) x.o x.o

private def idleVacuumFold {α : Type} (R : Split x.H K Y) (B : α → Op Y) :
    List α → Op K →L[ℂ] Op K
  | [] => ContinuousLinearMap.id ℂ (Op K)
  | j :: l => (idleVacuumFold R B l).comp (idleVacuumStep R (B j))

private theorem idleVacuumFold_apply {α : Type} (R : Split x.H K Y) (B : α → Op Y)
    (l : List α) (E : Op K) :
    idleVacuumFold R B l E =
      l.foldl (fun F j => stationVacuum x R (sandwich (B j) (R.right.pull F))) E := by
  induction l generalizing E with
  | nil => rfl
  | cons j l ih =>
      rw [idleVacuumFold, ContinuousLinearMap.comp_apply, ih, List.foldl_cons, idleVacuumStep_apply]

private theorem idleVacuumFold_bimodule {α : Type} (R : Split x.H K Y) (J : Split H I K)
    (B : α → Op Y) (hB : ∀ j E, Commute (B j) (R.right.pull (J.right.pull E))) (l : List α) :
    idleBimodule J (idleVacuumFold R B l) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons j l ih =>
      have hs := idleVacuumStep_bimodule R J (B j) (hB j)
      constructor
      · intro E F
        simp only [idleVacuumFold, ContinuousLinearMap.comp_apply, hs.1, ih.1]
      · intro E F
        simp only [idleVacuumFold, ContinuousLinearMap.comp_apply, hs.2, ih.2]

/-- The weighted vacuum fold satisfies the same complete error bound as the fixed-idle tests. -/
theorem stationIdleFold {c : Constants} {x : Realized c} {G H I K Y Z : Hilbert}
    {ι α : Type} [Fintype ι] [Fintype α]
    (R : Split x.H K Y) (J : Split H I K) (b : ℕ → I.E) (hb : Orthonormal ℂ b)
    (y : I.E) (hy : ‖y‖ = 1) (V : Iso G H)
    (C : ι → Channel H Z) (A : ι → Op Y) (B : ι → α → Op Y) (p : ι → ℝ)
    (hA : ∀ r E, Commute (A r) (R.right.pull (J.right.pull E)))
    (hB : ∀ r j E, Commute (B r j) (R.right.pull (J.right.pull E)))
    {δ : ℝ} (hδ : 0 ≤ δ) {Φ Ψ : Pull G Z} (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) :
    let one := fun (D : Op Y) (E : Op K) => stationVacuum x R (sandwich D (R.right.pull E))
    let fold := fun r (E : Op K) => (Finset.univ : Finset α).toList.foldl (fun F j => one (B r j) F) E
    let z := fun u => J.pair (V u) y
    (∀ E : ι → Op K, (∀ r, ‖E r‖ ≤ 1) →
      ‖(∑ r, one (A r) (E r)) - (∑ r, p r • fold r (E r))‖ ≤ δ) →
    (∀ X : Op Z, ∀ u v : G.E, ⟪u,Φ X v⟫_ℂ =
      ∑ r, ⟪z u,one (A r) (J.left.pull ((C r).pull X)) (z v)⟫_ℂ) →
    (∀ X : Op Z, ∀ u v : G.E, ⟪u,Ψ X v⟫_ℂ =
      ∑ r, ⟪z u,(p r • fold r (J.left.pull ((C r).pull X))) (z v)⟫_ℂ) →
    ErrorLE Φ Ψ δ := by
  dsimp only
  intro hNorm hReadΦ hReadΨ
  let l := (Finset.univ : Finset α).toList
  let T (r : ι) : Op K →L[ℂ] Op K := idleVacuumStep R (A r) - p r • idleVacuumFold R (B r) l
  have hT (r : ι) : idleBimodule J (T r) := by
    have hStep := idleVacuumStep_bimodule R J (A r) (hA r)
    have hFold := idleVacuumFold_bimodule R J (B r) (hB r) l
    constructor
    · intro E F
      simp only [T, sub_apply, smul_apply,
        hStep.1, hFold.1, mul_sub, mul_smul_comm]
    · intro E F
      simp only [T, sub_apply, smul_apply,
        hStep.2, hFold.2, sub_mul, smul_mul_assoc]
  refine stationIdleCompare J b hb y hy V C T (fun r => (hT r).1) (fun r => (hT r).2)
    hδ ?_ hΦ hΨ ?_
  · intro E hE
    simpa only [T, sub_apply, smul_apply,
      Finset.sum_sub_distrib, idleVacuumStep_apply, idleVacuumFold_apply, l] using hNorm E hE
  · intro X u v
    rw [hReadΦ X u v, hReadΨ X u v]
    simp only [T, sub_apply, smul_apply,
      inner_sub_right, Finset.sum_sub_distrib, idleVacuumStep_apply, idleVacuumFold_apply, l]

end QG.Scalar.Measurements.Stations
