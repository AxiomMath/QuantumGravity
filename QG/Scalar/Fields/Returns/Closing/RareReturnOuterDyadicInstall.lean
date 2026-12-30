import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicTransfer
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterClosedSlab
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySum

/-! The dyadic slab and boundary correction on closed local Stone groups. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_spectral_projection_mul from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSlabStone

variable {H : Hilbert}

/-- The signed boundary product only uses the two local unitaries at
the specified dates. In particular the compressed generators may be
unbounded. -/
theorem rareReturn_outer_closed_boundary (E : Spectrum H) {B : ℝ} (hB : 0 < B)
    (full diag : ℕ → Unitary H H)
    (hFull : ∀ j v, E.P (rareReturn_outerDyadicBoundaryWindow B j) (full j v) =
      full j (E.P (rareReturn_outerDyadicBoundaryWindow B j) v))
    (hDiag : ∀ j v, E.P (rareReturn_outerDyadicBoundaryWindow B j) (diag j v) =
      diag j (E.P (rareReturn_outerDyadicBoundaryWindow B j) v)) :
    let J := rareReturn_outerDyadicBoundaryWindow B
    let D := ⋃ j, J j
    ∃ C : Unitary H H,
      (∀ v, C (E.P Dᶜ v) = E.P Dᶜ v) ∧
      (∀ j v, E.P (J j) (C v) = C (E.P (J j) v)) ∧
      ∀ j v, C (E.P (J j) v) = diag j (full j (E.P (J j) v)) := by
  intro J D
  let I : ℕ → Set ℝ
    | 0 => Dᶜ
    | j+1 => J j
  let P (j : ℕ) := E.P (I j)
  let U : ℕ → Unitary H H
    | 0 => LinearIsometryEquiv.refl ℂ H.E
    | j+1 => (full j).trans (diag j)
  let T (j : ℕ) : Op H := (U j).toContinuousLinearEquiv.toContinuousLinearMap
  let A (j : ℕ) := T j * P j
  obtain ⟨hJ, hJd, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hI : ∀ j, MeasurableSet (I j)
    | 0 => (MeasurableSet.iUnion hJ).compl
    | j+1 => hJ j
  have hId : Pairwise fun i j => Disjoint (I i) (I j) := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact Set.disjoint_left.mpr (fun _ hc hw => hc (subset_iUnion J j hw))
    · exact Set.disjoint_left.mpr (fun _ hw hc => hc (subset_iUnion J i hw))
    · exact hJd (fun hij => h (congrArg Nat.succ hij))
  have hCover : (⋃ j, I j) = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro e
    by_cases he : e ∈ D
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
      exact Set.mem_iUnion.mpr ⟨j+1, hj⟩
    · exact Set.mem_iUnion.mpr ⟨0, he⟩
  have hProj (j : ℕ) : IsStarProjection (P j) := by
    refine ⟨?_, E.symm _ (hI j)⟩
    exact (outer_spectral_projection_mul E I hI hId j j).trans (ite_eq_left rfl)
  have hDisj (i j : ℕ) (hij : i ≠ j) : P i * P j = 0 :=
    (outer_spectral_projection_mul E I hI hId i j).trans (ite_eq_right hij)
  have hComm (j : ℕ) : P j * T j = T j * P j := by
    ext v
    cases j with
    | zero => rfl
    | succ j =>
      change E.P (J j) (diag j (full j v)) = diag j (full j (E.P (J j) v))
      rw [hDiag, hFull]
  have hLeft (j : ℕ) : star (T j) * T j = 1 := by
    ext v
    change (T j).adjoint (T j v) = v
    rw [show (T j).adjoint = (U j).symm.toContinuousLinearEquiv.toContinuousLinearMap
      from (U j).adjoint_eq_symm]
    exact (U j).symm_apply_apply v
  have hRight (j : ℕ) : T j * star (T j) = 1 := by
    ext v
    change T j ((T j).adjoint v) = v
    rw [show (T j).adjoint = (U j).symm.toContinuousLinearEquiv.toContinuousLinearMap
      from (U j).adjoint_eq_symm]
    exact (U j).apply_symm_apply v
  have hA (j : ℕ) : (A j).adjoint * A j = P j := by
    change star (T j * P j) * (T j * P j) = P j
    rw [star_mul, (hProj j).isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star (T j)),
      hLeft, one_mul, (hProj j).isIdempotentElem.eq]
  have hA' (j : ℕ) : A j * (A j).adjoint = P j := by
    change (T j * P j) * star (T j * P j) = P j
    rw [star_mul, (hProj j).isSelfAdjoint.star_eq, ← mul_assoc,
      mul_assoc (T j), (hProj j).isIdempotentElem.eq, ← hComm, mul_assoc, hRight, mul_one]
  have hSum (v : H.E) : HasSum (fun j => P j v) v := by
    simpa only [P, hCover, E.unit, one_apply_eq_self] using E.add I hI hId v
  obtain ⟨C, hC⟩ := exists_fittedUnitary_of_partialIsometries P P A
    hProj hProj hDisj hDisj hA hA' hSum hSum
  refine ⟨C, hC.source 0, ?_, fun j v => hC.source (j+1) v⟩
  intro j v
  have hPiece (k : ℕ) : P (j+1) (A k v) = if k = j+1 then A (j+1) v else 0 := by
    by_cases he : k = j+1
    · subst k
      rw [ite_eq_left rfl]
      change (P (j+1) * (T (j+1) * P (j+1))) v = _
      rw [← mul_assoc, hComm (j+1), mul_assoc, (hProj (j+1)).isIdempotentElem.eq]
    · rw [ite_eq_right he]
      change (P (j+1) * (T k * P k)) v = _
      rw [← hComm k, ← mul_assoc, hDisj _ _ (Ne.symm he), zero_mul]
      rfl
  have hs := (hC.forward_sum v).mapL (P (j+1))
  exact (hs.unique (by simpa only [hPiece] using
    (hasSum_ite_eq (j+1) (A (j+1) v)))).trans (hC.source (j+1) v).symm

/-- The same dyadic partition serves the closed diagonal group and the
signed boundary product. The installed factor fixes the bottom window
and transfers a laboratory energy ceiling by three in both directions. -/
theorem rareReturn_outer_dyadic_of_closed_groups (E : Spectrum H) (hE : E.nonnegative)
    {B : ℝ} (hB : 0 < B)
    (Z : ℕ → Spectrum H) (W : ℕ → ℝ → Unitary H H)
    (hStone : ∀ j, Stone (Z j) (W j))
    (hLaw : ∀ j s t v, W j s (W j t v) = W j (s+t) v)
    (hCont : ∀ j (v : H.E), Continuous fun t => W j t v)
    (hReduce : ∀ j t v, E.P (rareReturn_outerDyadicSlab B j) (W j t v) =
      W j t (E.P (rareReturn_outerDyadicSlab B j) v))
    (hOff : ∀ j t v, E.P (rareReturn_outerDyadicSlab B j) v = 0 → W j t v = v)
    (hZero : ∀ v, E.P (Iio B) v = v → Graph (Z 0).operator v 0)
    (full diag : ℕ → Unitary H H)
    (hFull : ∀ j v, E.P (rareReturn_outerDyadicBoundaryWindow B j) (full j v) =
      full j (E.P (rareReturn_outerDyadicBoundaryWindow B j) v))
    (hDiag : ∀ j v, E.P (rareReturn_outerDyadicBoundaryWindow B j) (diag j v) =
      diag j (E.P (rareReturn_outerDyadicBoundaryWindow B j) v)) (t : ℝ) :
    let I := rareReturn_outerDyadicSlab B
    let J := rareReturn_outerDyadicBoundaryWindow B
    ∃ (G : Spectrum H) (U : ℝ → Unitary H H) (C : Unitary H H), Stone G U ∧
      (∀ j v w, E.P (I j) v = v → (Graph G.operator v w ↔ Graph (Z j).operator v w)) ∧
      (∀ v, C (E.P (⋃ j, J j)ᶜ v) = E.P (⋃ j, J j)ᶜ v) ∧
      (∀ j v, C (E.P (J j) v) = diag j (full j (E.P (J j) v))) ∧
      let V := C.trans (U t)
      (∀ v, E.P (Iic (B/2)) v = v → V v = v ∧ V.symm v = v) ∧
      (∀ d > (0 : ℝ), ∀ v, E.P (Iic d) v = v →
        E.P (Iic (3*d)) (V v) = V v ∧ E.P (Iic (3*d)) (V.symm v) = V.symm v) ∧
      GraphControl E V ∧ GraphControl E V.symm := by
  intro I J
  obtain ⟨hI, hId, hCover, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨G, U, hU, hUComm, _, hGraph⟩ := rareReturn_outer_closed_slab_stone E I
    hI hId hCover Z W hStone hLaw hCont hReduce hOff
  obtain ⟨C, hCOff, hCComm, hC⟩ := rareReturn_outer_closed_boundary E hB full diag hFull hDiag
  have hInit (v : H.E) : U t (E.P (Iio B) v) = E.P (Iio B) v := by
    let u := E.P (Iio B) v
    have hu : E.P (Iio B) u = u :=
      outer_projection_of_subset E measurableSet_Iio measurableSet_Iio Subset.rfl v
    exact (rareReturn_outer_stone_fixes_kernel hU ((hGraph 0 u 0 hu).mpr (hZero u hu)) t).1
  obtain ⟨hFix, hForward, hInverse⟩ :=
    rareReturn_outer_dyadic_graphs E hE hB (U t) C hInit (hUComm t) hCOff hCComm
  exact ⟨G, U, C, hU, hGraph, hCOff, hC, hFix,
    fun _ hd _ hv => rareReturn_outer_dyadic_transfer E hB (U t) C hInit (hUComm t)
      hCOff hCComm hd hv, hForward, hInverse⟩

end QG.Scalar.Fields
