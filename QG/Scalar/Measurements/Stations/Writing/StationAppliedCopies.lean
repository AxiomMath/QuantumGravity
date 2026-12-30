import QG.Scalar.Measurements.Stations.Writing.StationAppliedSum
import QG.Scalar.Measurements.Stations.Writing.StationCopies
import QG.Scalar.Measurements.Stations.Writing.StationCopyLab
import QG.Scalar.Measurements.Stations.Writing.StationCopySeparate
import QG.Scalar.Measurements.Stations.Writing.StationCopySlice

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Records (swapLegs split_commute left_of_commute right_outer)
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

/-- The vacuum and bare equipment projections give the square-root bound on installed copies. -/
theorem StationCopies.applied {c : Constants} {x : Realized c} {ι α : Type}
    [Fintype α] {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
    {K Y : Hilbert} (C : StationCopies x Z) (R : Split x.H K Y)
    (row : α → ι) (hr : Function.Injective row) (P : α → Op K) (X : α → Y.E)
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hP : ∀ i, (P i).adjoint = P i ∧ P i * P i = P i)
    (hComm : ∀ i j, Commute (P i) (P j))
    (hFix : ∀ i j, i ≠ j → R.right.pull (P j) (X i) = X i)
    (hX : ∀ i, ‖X i‖ ≤ b ∧ ∀ u : K.E, ‖u‖ ≤ 1 → (∀ j, P j u = u) →
      ‖⟪R.pair x.o u,X i⟫_ℂ‖ ≤ d) :
    ‖∑ i, ((C.own (row i)).install R).pair (X i) (C.own (row i)).z‖ ≤
      Real.sqrt (Fintype.card α) * b + (Fintype.card α:ℝ) * d := by
  let copy (i : α) := C.own (row i)
  let lift (i : α) := pairWith ((copy i).install R) (copy i).z
  let vacuum : Op x.H := outer x.o x.o
  let field (i : α) := (copy i).J.left.pull vacuum
  let A (i : α) := R.left.pull (field i)
  let B (i : α) := R.right.pull (P i)
  let Q (i : α) := B i * A i
  let L := pairWith (swapLegs R) x.o
  have ho : ‖x.o‖ = 1 := Cutoffs.vacuumNorm x.D
  have hoo : ⟪x.o, x.o⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, ho]
  have hVacFix : vacuum x.o = x.o := by
    simp only [vacuum, outer, InnerProductSpace.rankOne_apply, hoo, one_smul]
  have hVacAdj : vacuum.adjoint = vacuum := InnerProductSpace.adjoint_rankOne _ _
  have hVacIdem : vacuum * vacuum = vacuum := by
    apply ContinuousLinearMap.ext
    intro v
    change vacuum (vacuum v) = vacuum v
    calc
      _ = vacuum (⟪x.o, v⟫_ℂ • x.o) := rfl
      _ = ⟪x.o, v⟫_ℂ • x.o := by rw [map_smul, hVacFix]
      _ = _ := rfl
  have hFieldVac (i : α) : field i x.o = x.o := by
    change (copy i).J.left.pull vacuum x.o = x.o
    rw [← (copy i).vacuum, (copy i).J.first, hVacFix]
  have hAAdj (i : α) : (A i).adjoint = A i := by
    change (R.left.pull ((copy i).J.left.pull vacuum)).adjoint = _
    rw [← pullAdjoint, ← pullAdjoint, hVacAdj]
  have hBAdj (i : α) : (B i).adjoint = B i := by
    change (R.right.pull (P i)).adjoint = _
    rw [← pullAdjoint, (hP i).1]
  have hAIdem (i : α) : A i * A i = A i := by
    change R.left.pull ((copy i).J.left.pull vacuum) *
      R.left.pull ((copy i).J.left.pull vacuum) = _
    rw [stationLeft_mul, stationLeft_mul, hVacIdem]
  have hBPull (E F : Op K) : R.right.pull E * R.right.pull F = R.right.pull (E * F) :=
    stationLeft_mul (swapLegs R) E F
  have hBIdem (i : α) : B i * B i = B i := by
    change R.right.pull (P i) * R.right.pull (P i) = _
    rw [hBPull, (hP i).2]
  have hAB (i j : α) : Commute (A i) (B j) := split_commute R _ _
  have hQ (i : α) : (Q i).adjoint = Q i ∧ Q i * Q i = Q i := by
    constructor
    · change ((B i).comp (A i)).adjoint = Q i
      rw [ContinuousLinearMap.adjoint_comp, hAAdj, hBAdj]
      exact (hAB i i).eq
    · change (B i * A i) * (B i * A i) = Q i
      rw [(hAB i i).mul_mul_mul_comm, hBIdem, hAIdem]
  have hQComm (i j : α) : Commute (Q i) (Q j) := by
    by_cases hij : i = j
    · subst j
      exact Commute.refl _
    have hAA : Commute (A i) (A j) := by
      show R.left.pull (field i) * R.left.pull (field j) =
        R.left.pull (field j) * R.left.pull (field i)
      rw [stationLeft_mul, stationLeft_mul, (C.commute _ _ (fun h => hij (hr h)) vacuum vacuum).eq]
    have hBB : Commute (B i) (B j) := by
      show R.right.pull (P i) * R.right.pull (P j) = R.right.pull (P j) * R.right.pull (P i)
      rw [hBPull, hBPull, (hComm i j).eq]
    exact (hBB.mul_right (hAB j i).symm).mul_left ((hAB i j).mul_right hAA)

  have hLiftNorm (i : α) (v : Y.E) : ‖lift i v‖ = ‖v‖ := by
    change ‖((copy i).install R).pair v (copy i).z‖ = ‖v‖
    rw [pairNorm, (copy i).unit, mul_one]
  have hLiftInner (i : α) (u v : Y.E) : ⟪lift i u, lift i v⟫_ℂ = ⟪u, v⟫_ℂ := by
    change ⟪((copy i).install R).pair u (copy i).z, ((copy i).install R).pair v (copy i).z⟫_ℂ = _
    rw [((copy i).install R).inner]
    simp [inner_self_eq_norm_sq_to_K, (copy i).unit]
  have hEquipment (i j : α) (v : Y.E) : B j (lift i v) = lift i (B j v) := by
    calc
      _ = ((copy i).install R).left.pull (B j) (lift i v) :=
        DFunLike.congr_fun ((copy i).equipment R (P j)).symm _
      _ = _ := ((copy i).install R).first _ _ _
  have hOtherField (i j : α) (hij : i ≠ j) (v : Y.E) : A j (lift i v) = lift i v := by
    let J := (copy i).J
    let U := sandwich (pairWith (swapLegs J) x.o) (field j)
    have hU : J.right.pull U = field j :=
      left_of_commute (swapLegs J) x.o ho (field j)
        (C.commute _ _ (fun h => hij (hr h.symm)) vacuum)
    have hPair : J.pair x.o (U (copy i).z) = J.pair x.o (copy i).z := by
      rw [← J.second, hU]
      change field j ((copy i).J.pair x.o (copy i).z) = (copy i).J.pair x.o (copy i).z
      rw [(copy i).vacuum, hFieldVac]
    have hZ : U (copy i).z = (copy i).z := by
      let M := pairWith (swapLegs J) x.o
      change M (U (copy i).z) = M (copy i).z at hPair
      have hZero : ‖M (U (copy i).z - (copy i).z)‖ = 0 := by rw [map_sub, hPair, sub_self, norm_zero]
      change ‖(swapLegs J).pair (U (copy i).z - (copy i).z) x.o‖ = 0 at hZero
      rw [pairNorm, ho, mul_one] at hZero
      exact sub_eq_zero.mp (norm_eq_zero.mp hZero)
    have hInstalled : ((copy i).install R).right.pull U = A j :=
      ((copy i).complement R U).trans (congrArg R.left.pull hU)
    change A j (((copy i).install R).pair v (copy i).z) = ((copy i).install R).pair v (copy i).z
    rw [← hInstalled, ((copy i).install R).second, hZ]
  have hQFix (i j : α) (hij : i ≠ j) : Q j (lift i (X i)) = lift i (X i) := by
    change B j (A j (lift i (X i))) = _
    rw [hOtherField i j hij, hEquipment, hFix i j hij]

  have hColumn (i : α) (u : K.E) : Q i (R.pair x.o u) = R.pair x.o (P i u) := by
    change R.right.pull (P i) (R.left.pull (field i) (R.pair x.o u)) = _
    rw [R.first, hFieldVac, R.second]
  have hInit (i : α) (u : K.E) : lift i (R.pair x.o u) = R.pair x.o u := (copy i).initial R u
  have hProject (i : α) : Q i (lift i (X i)) = R.pair x.o (P i (L.adjoint (X i))) := by
    have hOrdinary : R.left.pull vacuum = L.comp L.adjoint := right_outer (swapLegs R) x.o x.o
    have hField : A i (lift i (X i)) = lift i ((R.left.pull vacuum) (X i)) := by
      change R.left.pull ((copy i).J.left.pull vacuum)
        (((copy i).install R).pair (X i) (copy i).z) = _
      rw [← (copy i).field R vacuum, ((copy i).install R).first]
      rfl
    change B i (A i (lift i (X i))) = _
    rw [hField, hOrdinary, ContinuousLinearMap.comp_apply]
    change B i (lift i (R.pair x.o (L.adjoint (X i)))) = _
    rw [hInit]
    exact R.second _ _ _

  apply stationAppliedSum Q (fun i => lift i (X i)) hb hQ hQFix hQComm
  intro i
  refine ⟨by rw [hLiftNorm]; exact (hX i).1, ?_⟩
  let w := P i (L.adjoint (X i))
  have hW (j : α) : P j w = w := by
    by_cases hij : i = j
    · subst j
      exact DFunLike.congr_fun (hP i).2 (L.adjoint (X i))
    have h := DFunLike.congr_fun (hQComm j i).eq (lift i (X i))
    change Q j (Q i (lift i (X i))) = Q i (Q j (lift i (X i))) at h
    rw [hQFix i j hij, hProject, hColumn] at h
    change L (P j w) = L w at h
    have hZero : ‖L (P j w - w)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
    change ‖(swapLegs R).pair (P j w - w) x.o‖ = 0 at hZero
    rw [pairNorm, ho, mul_one] at hZero
    exact sub_eq_zero.mp (norm_eq_zero.mp hZero)
  rw [hProject, pairNorm, ho, one_mul]
  change ‖w‖ ≤ d
  by_cases hw : w = 0
  · simpa [hw] using hd
  let u := NormedSpace.normalize w
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hw
  have hU (j : α) : P j u = u := by
    change ((P j).restrictScalars ℝ) (‖w‖⁻¹ • w) = ‖w‖⁻¹ • w
    rw [map_smul]
    exact congrArg (fun v : K.E => ‖w‖⁻¹ • v) (hW j)
  have hTest : ⟪R.pair x.o u, X i⟫_ℂ = ⟪u, w⟫_ℂ := by
    calc
      _ = ⟪lift i (R.pair x.o u), lift i (X i)⟫_ℂ := (hLiftInner _ _ _).symm
      _ = ⟪Q i (R.pair x.o u), lift i (X i)⟫_ℂ := by rw [hInit, hColumn, hU]
      _ = ⟪R.pair x.o u, Q i (lift i (X i))⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, (hQ i).1]
      _ = _ := by rw [hProject, R.inner, hoo, one_mul]
  have hNorm : ‖⟪u, w⟫_ℂ‖ = ‖w‖ := by
    calc
      _ = ‖⟪u, ‖w‖ • u⟫_ℂ‖ :=
        congrArg (fun v : K.E => ‖⟪u, v⟫_ℂ‖) (NormedSpace.norm_smul_normalize w).symm
      _ = _ := by
        rw [← algebraMap_smul ℂ ‖w‖ u]
        change ‖⟪u, (‖w‖ : ℂ) • u⟫_ℂ‖ = ‖w‖
        simp [inner_self_eq_norm_sq_to_K, hu, Complex.norm_real]
  simpa only [hTest, hNorm] using (hX i).2 u hu.le hU

end QG.Scalar.Measurements.Stations
