import QG.Scalar.Fields.Returns.Closing.RareReturnOuterSlabStone
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterInstalledOrder

/-! The boundary correction is the direct sum of the signed
full and diagonal compressed groups on each original boundary. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private boundedAdd from QG.Spectral.Continuous
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_boundary_projection_zero from QG.Scalar.Fields.Returns.Closing.RareReturnOuterInstalledOrder

local instance outerBoundaryNormedAlgebraRat {H : Hilbert} : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

variable {H : Hilbert}

private theorem outer_projection_compl (E : Spectrum H) {D : Set ℝ} (hD : MeasurableSet D)
    (v : H.E) : E.P D v + E.P Dᶜ v = v := by
  have h : ind D + ind Dᶜ = (1 : ℝ → ℂ) := by
    funext e
    by_cases he : e ∈ D <;> simp [ind, he]
  rw [← boundedInd E hD, ← boundedInd E hD.compl,
    ← boundedAdd _ (indBB hD) (indBB hD.compl), h, boundedOne]

/-- Construct the boundary correction at its literal signed dates.
Each term is the difference of the exact two compressed unitary actions
on that boundary, and the complement block is exactly the identity. -/
theorem rareReturn_outer_boundary_stone (E : Spectrum H) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hDisjoint : Pairwise fun i j => Disjoint (J i) (J j))
    (K Kdiag : ℕ → Op H) (hK : ∀ j, IsSelfAdjoint (K j))
    (hKdiag : ∀ j, IsSelfAdjoint (Kdiag j)) (t : ℝ) :
    let D := ⋃ j, J j
    let A (j : ℕ) := E.P (J j) * K j * E.P (J j)
    let Ad (j : ℕ) := E.P (J j) * Kdiag j * E.P (J j)
    ∃ C : Unitary H H,
      (∀ v, C (E.P Dᶜ v) = E.P Dᶜ v) ∧
      (∀ j v, E.P (J j) (C v) = C (E.P (J j) v)) ∧
      ∀ v, HasSum (fun j =>
        let u := E.P (J j) v
        exp ((-t) • (Complex.I • Ad j)) (exp (t • (Complex.I • A j)) u) - u)
        (C v-v) := by
  intro D A Ad
  let B : ℕ → Set ℝ
    | 0 => Dᶜ
    | j+1 => J j
  have hD : MeasurableSet D := MeasurableSet.iUnion hJ
  have hSub (j : ℕ) : J j ⊆ D := subset_iUnion J j
  have hB : ∀ j, MeasurableSet (B j)
    | 0 => hD.compl
    | j+1 => hJ j
  have hBD : Pairwise fun i j => Disjoint (B i) (B j) := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact Set.disjoint_left.mpr (fun _ hc hw => hc (hSub _ hw))
    · exact Set.disjoint_left.mpr (fun _ hw hc => hc (hSub _ hw))
    · exact hDisjoint (fun he => h (congrArg Nat.succ he))
  have hCover : (⋃ j, B j) = univ := by
    refine Set.eq_univ_iff_forall.mpr (fun e => ?_)
    by_cases he : e ∈ D
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
      exact Set.mem_iUnion.mpr ⟨j+1, hj⟩
    · exact Set.mem_iUnion.mpr ⟨0, he⟩
  let extend (F : ℕ → Op H) : ℕ → Op H
    | 0 => 0
    | j+1 => F j
  have hSelf (F : ℕ → Op H) (hF : ∀ j, IsSelfAdjoint (F j)) : ∀ j, IsSelfAdjoint (extend F j)
    | 0 => IsSelfAdjoint.zero (Op H)
    | j+1 => hF j
  obtain ⟨_, U, _, hComm, hOn, _⟩ := rareReturn_outer_slab_stone E B hB hBD hCover
    (extend K) (hSelf K hK)
  obtain ⟨_, Ud, _, hCommD, hOnD, _⟩ := rareReturn_outer_slab_stone E B hB hBD hCover
    (extend Kdiag) (hSelf Kdiag hKdiag)
  let C := (U t).trans (Ud (-t))
  have hProj (j : ℕ) (v : H.E) : E.P (B j) (E.P (B j) v) = E.P (B j) v :=
    outer_projection_of_subset E (hB j) (hB j) Subset.rfl v
  have hFix (v : H.E) : C (E.P Dᶜ v) = E.P Dᶜ v := by
    change Ud (-t) (U t (E.P (B 0) v)) = E.P (B 0) v
    have h0 (t' : ℝ) :
        exp (t' • (Complex.I • (E.P (B 0) * (0 : Op H) * E.P (B 0)))) (E.P (B 0) v) =
          E.P (B 0) v := by simp
    rw [(hOn t 0 _ (hProj 0 v)).trans (h0 _), (hOnD (-t) 0 _ (hProj 0 v)).trans (h0 _)]
  have hRead (j : ℕ) (v : H.E) : C (E.P (J j) v) =
      exp ((-t) • (Complex.I • Ad j)) (exp (t • (Complex.I • A j)) (E.P (J j) v)) := by
    change Ud (-t) (U t (E.P (B (j+1)) v)) = _
    have hw : E.P (B (j+1)) (U t (E.P (B (j+1)) v)) =
        U t (E.P (B (j+1)) v) := by rw [hComm t (j+1), hProj (j+1) v]
    rw [hOnD (-t) (j+1) _ hw, hOn t (j+1) _ (hProj (j+1) v)]
  refine ⟨C, hFix, fun j v => ?_, fun v => ?_⟩
  · change E.P (B (j+1)) (Ud (-t) (U t v)) = Ud (-t) (U t (E.P (B (j+1)) v))
    rw [hCommD (-t) (j+1) (U t v), hComm t (j+1) v]
  let T : Op H := C.toContinuousLinearEquiv.toContinuousLinearMap - 1
  have hZero : T (E.P Dᶜ v) = 0 := by
    change C (E.P Dᶜ v) - E.P Dᶜ v = 0
    rw [hFix, sub_self]
  have hSum : HasSum (fun j => T (E.P (J j) v)) (T (E.P D v)) := (E.add J hJ hDisjoint v).mapL T
  have hWhole : T (E.P D v) = C v-v := by
    have he := congrArg T (outer_projection_compl E hD v)
    rw [map_add, hZero, add_zero] at he
    exact he
  rw [hWhole] at hSum
  refine hSum.congr_fun (fun j => ?_)
  change exp ((-t) • (Complex.I • Ad j)) (exp (t • (Complex.I • A j)) (E.P (J j) v)) -
    E.P (J j) v = C (E.P (J j) v) - E.P (J j) v
  rw [hRead]

/-- A diagonal compression with zero initial block gives a true low-energy
fixed window. The corrected slab uses the same physical dates on the
original bounded cores and exact signed boundary sum. -/
theorem rareReturn_outer_corrected_slab_fixes_window (E : Spectrum H)
    (I J : ℕ → Set ℝ) (hI : ∀ j, MeasurableSet (I j)) (hJ : ∀ j, MeasurableSet (J j))
    (hId : Pairwise fun i j => Disjoint (I i) (I j))
    (hJd : Pairwise fun i j => Disjoint (J i) (J j)) (hCover : (⋃ j, I j) = univ)
    (K L Ldiag : ℕ → Op H) (hK : ∀ j, IsSelfAdjoint (K j))
    (hL : ∀ j, IsSelfAdjoint (L j)) (hLd : ∀ j, IsSelfAdjoint (Ldiag j))
    {d l : ℝ} (hInit : Iic d ⊆ I 0) (hK₀ : ∀ v, E.P (I 0) v = v →
      (E.P (I 0) * K 0 * E.P (I 0)) v = 0)
    (hfloor : d < l) (hJfloor : ∀ j, J j ⊆ Ici l) (t : ℝ) :
    ∃ (G : Spectrum H) (U : ℝ → Unitary H H) (C : Unitary H H), Stone G U ∧
      (∀ j v, E.P (I j) v = v → Graph G.operator v ((E.P (I j) * K j * E.P (I j)) v)) ∧
      ∀ v, E.P (Iic d) v = v → (C.trans (U t)) v = v ∧ (C.trans (U t)).symm v = v := by
  obtain ⟨G, U, hU, _, _, hGraph⟩ := rareReturn_outer_slab_stone E I hI hId hCover K hK
  obtain ⟨C, _, _, hSum⟩ := rareReturn_outer_boundary_stone E J hJ hJd L Ldiag hL hLd t
  refine ⟨G, U, C, hU, hGraph, fun v hv => ?_⟩
  have hProj : E.P (I 0) v = v := by
    conv_lhs => rw [← hv]
    exact (outer_projection_of_subset E measurableSet_Iic (hI 0) hInit v).trans hv
  have hKernel : Graph G.operator v 0 := (hK₀ v hProj) ▸ hGraph 0 v hProj
  have hC : C v = v := by
    have hS := hSum v
    have hTerm (j : ℕ) : E.P (J j) v = 0 := outer_boundary_projection_zero E (hJ j)
      hfloor (hJfloor j) hv
    simp only [hTerm, map_zero, sub_zero] at hS
    exact sub_eq_zero.mp (hS.unique hasSum_zero)
  have hFix : (C.trans (U t)) v = v := by
    rw [LinearIsometryEquiv.trans_apply, hC, (rareReturn_outer_stone_fixes_kernel hU hKernel _).1]
  exact ⟨hFix, (C.trans (U t)).symm_apply_eq.mpr hFix.symm⟩

end QG.Scalar.Fields
