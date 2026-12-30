import QG.Scalar.Integration.Splitting.RegisteredColourPartition
import QG.Scalar.Integration.Splitting.RegisteredOuterWord

/-! Exact commutation and squared norm bounds on the installed energy pieces. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Scattering
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesConversion
open QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open private spectral_partition_parseval from QG.Scalar.Integration.Splitting.RegisteredColourPartition
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private Installed.readback from QG.Scalar.Integration.Splitting.RegisteredSpeciesEnds
open BoundedInteraction.Group (exponentialGroup exponentialGroup_apply)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

private theorem conversion_spectral_commute (E : Spectrum H) {I J : Set ℝ}
    (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    Function.Commute (E.P I) (E.P J) := by
  intro v
  change (E.P I * E.P J) v = (E.P J * E.P I) v
  rw [← E.inter _ _ hI hJ, ← E.inter _ _ hJ hI, inter_comm]

private theorem conversion_spectral_hasSum (E : Spectrum H) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hApart : Pairwise fun i j => Disjoint (J i) (J j))
    (hCover : (⋃ j, J j) = univ) (v : H.E) : HasSum (fun j => E.P (J j) v) v := by
  simpa only [hCover, E.unit, one_apply_eq_self] using E.add J hJ hApart v

private theorem conversion_patch_commute (E : Spectrum H) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hApart : Pairwise fun i j => Disjoint (J i) (J j))
    (hCover : (⋃ j, J j) = univ) (Q : Unitary H H) (P : Op H)
    (hP : ∀ j, Function.Commute (E.P (J j)) P)
    (A : ℕ → Unitary H H) (hA : ∀ j, Function.Commute P (A j))
    (hOn : ∀ j v, Q (E.P (J j) v) = A j (E.P (J j) v)) :
    Function.Commute P Q := by
  intro v
  let W := unitaryOp Q
  have hs := conversion_spectral_hasSum E J hJ hApart hCover v
  apply ((hs.mapL W).mapL P).unique
  apply ((hs.mapL P).mapL W).congr_fun
  intro j
  change P (Q (E.P (J j) v)) = Q (P (E.P (J j) v))
  symm
  rw [← hP j v, hOn j, hP j v, ← hA j, hOn j]

private theorem conversion_commute_inverse (Q : Unitary H H) (P : Op H)
    (hP : Function.Commute P Q) : Function.Commute P Q.symm := by
  intro v
  apply Q.injective
  rw [← hP, Q.apply_symm_apply, Q.apply_symm_apply]

private theorem conversion_patch_inverse {E : Spectrum H} {J : ℕ → Set ℝ}
    {Q : Unitary H H} {A : ℕ → Unitary H H}
    (hOn : ∀ j v, Q (E.P (J j) v) = A j (E.P (J j) v))
    (hReduce : ∀ j, Function.Commute (E.P (J j)) (A j)) :
    ∀ j v, Q.symm (E.P (J j) v) = (A j).symm (E.P (J j) v) := by
  intro j v
  apply Q.injective
  rw [Q.apply_symm_apply, ← conversion_commute_inverse _ _ (hReduce j) v,
    hOn j, ← hReduce j, (A j).apply_symm_apply]

private theorem conversion_patch_error (E : Spectrum H) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hApart : Pairwise fun i j => Disjoint (J i) (J j))
    (hCover : (⋃ j, J j) = univ) (Q : Unitary H H) (R : Op H)
    (hR : ∀ j, Function.Commute (E.P (J j)) R)
    (hQ : ∀ j, Function.Commute (E.P (J j)) Q)
    {ε : ℝ} (hε : 0 ≤ ε) (v : H.E)
    (hLocal : ∀ j, ‖R (Q (E.P (J j) v))‖ ≤ ε * ‖E.P (J j) v‖) :
    ‖R (Q v)‖ ≤ ε * ‖v‖ := by
  have hOut := spectral_partition_parseval E J hJ hApart hCover (R (Q v))
  have hIn := (spectral_partition_parseval E J hJ hApart hCover v).mul_left (ε ^ 2)
  have hLe (j : ℕ) : ‖E.P (J j) (R (Q v))‖ ^ 2 ≤ ε ^ 2 * ‖E.P (J j) v‖ ^ 2 := by
    rw [hR j, hQ j, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hLocal j) _
  have hh : ‖R (Q v)‖ ^ 2 ≤ (ε * ‖v‖) ^ 2 := by
    rw [mul_pow, ← hOut.tsum_eq, ← hIn.tsum_eq]
    exact hOut.summable.tsum_le_tsum hLe hIn.summable
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [pow_two] using hh)

private theorem conversion_patch_estimate (E X : Spectrum H) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hApart : Pairwise fun i j => Disjoint (J i) (J j))
    (hCover : (⋃ j, J j) = univ) (Q : Unitary H H) (A : ℕ → Unitary H H)
    (hOn : ∀ j v, Q (E.P (J j) v) = A j (E.P (J j) v))
    (hReduce : ∀ j, Function.Commute (E.P (J j)) (A j))
    (hX : ∀ I D, MeasurableSet I → MeasurableSet D → Function.Commute (E.P I) (X.P D))
    {f g s t ε : ℝ} (hε : 0 ≤ ε) (v : H.E)
    (hv : E.P (Iic f) v = v) (hx : X.P (Iic s) v = v)
    (hLocal : ∀ j w, E.P (J j) w = w → E.P (Iic f) w = w → X.P (Iic s) w = w →
      E.P (Iic g) (A j w) = A j w ∧ ‖X.P (Ioi t) (A j w)‖ ≤ ε * ‖w‖) :
    E.P (Iic g) (Q v) = Q v ∧ ‖X.P (Ioi t) (Q v)‖ ≤ ε * ‖v‖ := by
  have hDiag (j : ℕ) : Function.Commute (E.P (J j)) Q := by
    intro v
    let T := unitaryOp Q
    have hs := conversion_spectral_hasSum E J hJ hApart hCover v
    have hOnly (i : ℕ) (hi : i ≠ j) (w : H.E) :
        E.P (J j) (E.P (J i) w) = 0 := by
      change (E.P (J j) * E.P (J i)) w = 0
      rw [← E.inter _ _ (hJ j) (hJ i), (hApart hi.symm).inter_eq]
      exact (lawZero E MeasurableSet.empty w).mp measure_empty
    have hD (i : ℕ) : E.P (J j) (Q (E.P (J i) v)) = if i = j then Q (E.P (J j) v) else 0 := by
      rw [hOn i]
      by_cases hi : i = j
      · subst i
        rw [ite_eq_left rfl, hOn j, hReduce j]
        exact congrArg (A j) (outer_projection_of_subset E (hJ j) (hJ j) Subset.rfl v)
      · have he : A i (E.P (J i) v) = E.P (J i) (A i (E.P (J i) v)) := by
          rw [hReduce i, outer_projection_of_subset E (hJ i) (hJ i) Subset.rfl v]
        rw [ite_eq_right hi]
        exact (congrArg (E.P (J j)) he).trans (hOnly i hi _)
    exact ((hs.mapL T).mapL (E.P (J j))).unique
      ((hasSum_ite_eq j (Q (E.P (J j) v))).congr_fun hD)
  have hEach (j : ℕ) :
      E.P (Iic g) (Q (E.P (J j) v)) = Q (E.P (J j) v) ∧
      ‖X.P (Ioi t) (Q (E.P (J j) v))‖ ≤ ε * ‖E.P (J j) v‖ := by
    rw [hOn j]
    exact hLocal j _ (outer_projection_of_subset E (hJ j) (hJ j) Subset.rfl v)
      ((conversion_spectral_commute E (hJ j) measurableSet_Iic v).symm.trans (congrArg _ hv))
      ((hX _ _ (hJ j) measurableSet_Iic v).symm.trans (congrArg _ hx))
  refine ⟨?_, conversion_patch_error E J hJ hApart hCover Q _
    (fun j => hX _ _ (hJ j) measurableSet_Ioi) hDiag hε v (fun j => (hEach j).2)⟩
  let T := unitaryOp Q
  have hSum := (conversion_spectral_hasSum E J hJ hApart hCover v).mapL T
  exact ((hSum.mapL (E.P (Iic g))).congr_fun (fun j => (hEach j).1.symm)).unique hSum

private def conversionBoundaryCells (B : ℝ) : ℕ → Set ℝ
  | 0 => (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ
  | j+1 => rareReturn_outerDyadicBoundaryWindow B j

private theorem conversionBoundaryCells_laws {B : ℝ} (hB : 0 < B) :
    (∀ j, MeasurableSet (conversionBoundaryCells B j)) ∧
      Pairwise (fun i j => Disjoint (conversionBoundaryCells B i) (conversionBoundaryCells B j)) ∧
      (⋃ j, conversionBoundaryCells B j) = univ := by
  obtain ⟨hJ, hApart, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  refine ⟨fun j => ?_, ?_, ?_⟩
  · cases j
    · exact (MeasurableSet.iUnion hJ).compl
    · exact hJ _
  · rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact Set.disjoint_left.mpr (fun _ hc hw => hc (mem_iUnion.mpr ⟨j, hw⟩))
    · exact Set.disjoint_left.mpr (fun _ hw hc => hc (mem_iUnion.mpr ⟨i, hw⟩))
    · exact hApart (fun he => h (congrArg Nat.succ he))
  · apply Set.eq_univ_iff_forall.mpr
    intro e
    by_cases he : e ∈ ⋃ j, rareReturn_outerDyadicBoundaryWindow B j
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
      exact Set.mem_iUnion.mpr ⟨j+1, hj⟩
    · exact Set.mem_iUnion.mpr ⟨0, he⟩

local instance {H : Hilbert} : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ _

private theorem conversion_exp_commute (P K : Op H) (hK : IsSelfAdjoint K) (t : ℝ)
    (h : Function.Commute P K) : Function.Commute P ((exponentialGroup K hK).U t) := by
  have hc : Commute P K := ContinuousLinearMap.ext h
  have hs : Commute P (t • (Complex.I • K)) := (hc.smul_right Complex.I).smul_right t
  intro v
  simp only [exponentialGroup_apply]
  exact DFunLike.congr_fun hs.exp_right.eq v

variable {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ} {a : ℝ} {ha : 0 < a}
    {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ} {V : Unitary completedHilbert completedHilbert}

/-- A spectral event shared by all three exact compressed generators
commutes with the installed conversion in both orientations. -/
theorem sharp_conversion_installed_commutes (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    (hL : ∀ j, IsSelfAdjoint (L j)) (P : Op completedHilbert)
    (hP : ∀ I, MeasurableSet I → Function.Commute ((base c).F.energy.P I) P)
    (hSlab : ∀ j, Function.Commute P (Kslab D c s stage ha L B first j))
    (hFull : ∀ j, Function.Commute P (Kfull D c s stage ha L B first j))
    (hDiag : ∀ j, Function.Commute P (Kdiag D c s stage ha L B first j)) :
    Function.Commute P V ∧ Function.Commute P V.symm := by
  let E := (base c).F.energy
  let t := -1 / c.hbar
  let A j := (exponentialGroup _ (slab_laws D c s stage ha L B first hL hB j).1).U t
  let F j := (exponentialGroup _ (full_laws D c s stage ha L B first hL hB j).1).U t
  let G j := (exponentialGroup _ (diag_laws D c s stage ha L B first hL hB j).1).U (-t)
  obtain ⟨U, C, rfl, hU, hOff, hOn, _, _⟩ := Installed.readback h hB hL
  obtain ⟨hI, hApartI, hCoverI, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJ, hApartJ, hCoverJ⟩ := conversionBoundaryCells_laws hB
  let W : ℕ → Unitary completedHilbert completedHilbert
    | 0 => LinearIsometryEquiv.refl ℂ completedHilbert.E
    | j+1 => (F j).trans (G j)
  have hPcU : Function.Commute P U :=
    conversion_patch_commute E _ hI hApartI hCoverI U P (fun j => hP _ (hI j)) A
      (fun j => conversion_exp_commute P _ _ _ (hSlab j)) hU
  have hPcC : Function.Commute P C := by
    refine conversion_patch_commute E _ hJ hApartJ hCoverJ C P (fun j => hP _ (hJ j)) W ?_ ?_
    · intro j
      cases j with
      | zero => exact fun _ => rfl
      | succ j =>
        have hF : Function.Commute P (F j) := conversion_exp_commute P _ _ _ (hFull j)
        have hG : Function.Commute P (G j) := conversion_exp_commute P _ _ _ (hDiag j)
        exact hG.comp_right hF
    · intro j
      cases j
      · exact hOff
      · exact hOn _
  have hComp : Function.Commute P (C.trans U) := hPcU.comp_right hPcC
  exact ⟨hComp, conversion_commute_inverse _ P hComp⟩

end QG.Scalar.Dynamics.Radiation
