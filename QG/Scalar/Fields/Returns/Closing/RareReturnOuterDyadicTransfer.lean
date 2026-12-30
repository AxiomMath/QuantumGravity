import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicSlabs

/-! Exact two-sided energy support of the boundary-corrected dyadic factor
in Volume I, equations `sp:I:qu:slab-op` and `sp:I:qu:band-colours`. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

variable {H : Hilbert}

private theorem outer_projection_commutes_inverse (E : Spectrum H)
    (I : Set ℝ) (U : Unitary H H)
    (h : ∀ v, E.P I (U v) = U (E.P I v)) (v : H.E) :
    E.P I (U.symm v) = U.symm (E.P I v) := by
  apply U.injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← h, LinearIsometryEquiv.apply_symm_apply]

private theorem outer_fixed_inverse (U : Unitary H H) {v : H.E}
    (h : U v = v) : U.symm v = v :=
  U.symm_apply_eq.mpr h.symm

/-- The boundary correction transfers a laboratory energy ceiling by
at most `3/2` in either direction, including the exact identity on the
complement of the boundary windows. -/
theorem rareReturn_outer_boundary_transfer (E : Spectrum H) {B : ℝ} (hB : 0 < B)
    (C : Unitary H H)
    (hOff : ∀ v, C (E.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
      E.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hComm : ∀ j v, E.P (rareReturn_outerDyadicBoundaryWindow B j) (C v) =
      C (E.P (rareReturn_outerDyadicBoundaryWindow B j) v))
    {d : ℝ} (hd : 0 < d) {v : H.E} (hv : E.P (Iic d) v = v) :
    E.P (Iic ((3/2)*d)) (C v) = C v ∧
      E.P (Iic ((3/2)*d)) (C.symm v) = C.symm v := by
  let J := rareReturn_outerDyadicBoundaryWindow B
  let D := ⋃ j, J j
  let I : ℕ → Set ℝ
    | 0 => Dᶜ
    | j+1 => J j
  obtain ⟨hJ, hJd, _, hRatio⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hD : MeasurableSet D := MeasurableSet.iUnion hJ
  have hI (j : ℕ) : MeasurableSet (I j) := by
    cases j with
    | zero => exact hD.compl
    | succ j => exact hJ j
  have hId : Pairwise fun i j => Disjoint (I i) (I j) := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact Set.disjoint_left.mpr (fun _ ht hw => ht (subset_iUnion J j hw))
    · exact Set.disjoint_left.mpr (fun _ hw ht => ht (subset_iUnion J i hw))
    · exact hJd (fun hij => h (congrArg Nat.succ hij))
  have hCover : (⋃ j, I j) = univ := by
    refine Set.eq_univ_iff_forall.mpr (fun e => ?_)
    by_cases he : e ∈ D
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
      exact Set.mem_iUnion.mpr ⟨j+1, hj⟩
    · exact Set.mem_iUnion.mpr ⟨0, he⟩
  have hC (v : H.E) : E.P (I 0) (C v) = C (E.P (I 0) v) := by
    have hDComm : E.P D (C v) = C (E.P D v) :=
      (E.add J hJ hJd (C v)).unique (((E.add J hJ hJd v).mapL
        C.toContinuousLinearEquiv.toContinuousLinearMap).congr_fun (fun j => hComm j v))
    change E.P Dᶜ (C v) = C (E.P Dᶜ v)
    apply add_left_cancel (a := C (E.P D v))
    calc
      _ = E.P D (C v) + E.P Dᶜ (C v) :=
        congrArg (fun y => y + E.P Dᶜ (C v)) hDComm.symm
      _ = C v := outer_projection_compl E hD (C v)
      _ = _ := by rw [← map_add, outer_projection_compl E hD]
  have hAll (j : ℕ) (v : H.E) : E.P (I j) (C v) = C (E.P (I j) v) := by
    cases j with
    | zero => exact hC v
    | succ j => exact hComm j v
  have hTransfer (U : Unitary H H) (hInit : ∀ w, U (E.P (I 0) w) = E.P (I 0) w)
      (hDiag : ∀ j w, E.P (I j) (U w) = U (E.P (I j) w)) :
      E.P (Iic ((3/2)*d)) (U v) = U v := by
    apply rareReturn_outer_diagonal_transfer E I hI hId hCover (by norm_num) _ U
      hInit hDiag hd hv
    rintro (_ | j) hj u hu
    · exact (hj rfl).elim
    · exact hRatio j hu
  exact ⟨hTransfer C hOff hAll, hTransfer C.symm (fun w => outer_fixed_inverse C (hOff w))
    (fun j => outer_projection_commutes_inverse E (I j) C (hAll j))⟩

/-- The physical order is boundary correction followed by the diagonal
slab flow. The two exact ceiling prices multiply to three for the map
and its inverse. -/
theorem rareReturn_outer_dyadic_transfer (E : Spectrum H) {B : ℝ} (hB : 0 < B)
    (U C : Unitary H H)
    (hInit : ∀ v, U (E.P (Iio B) v) = E.P (Iio B) v)
    (hDiag : ∀ j v, E.P (rareReturn_outerDyadicSlab B j) (U v) =
      U (E.P (rareReturn_outerDyadicSlab B j) v))
    (hOff : ∀ v, C (E.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
      E.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hComm : ∀ j v, E.P (rareReturn_outerDyadicBoundaryWindow B j) (C v) =
      C (E.P (rareReturn_outerDyadicBoundaryWindow B j) v))
    {d : ℝ} (hd : 0 < d) {v : H.E} (hv : E.P (Iic d) v = v) :
    E.P (Iic (3*d)) ((C.trans U) v) = (C.trans U) v ∧
      E.P (Iic (3*d)) ((C.trans U).symm v) = (C.trans U).symm v := by
  obtain ⟨hI, hId, hCover, hRatio⟩ := rareReturn_outerDyadicSlab_laws hB
  have transfer (V : Unitary H H) (hInitial : ∀ w, V (E.P (Iio B) w) = E.P (Iio B) w)
      (hDiagonal : ∀ j w, E.P (rareReturn_outerDyadicSlab B j) (V w) =
        V (E.P (rareReturn_outerDyadicSlab B j) w))
      {e : ℝ} (he : 0 < e) {w : H.E} (hw : E.P (Iic e) w = w) :
      E.P (Iic (2*e)) (V w) = V w :=
    rareReturn_outer_diagonal_transfer E _ hI hId hCover (by norm_num) hRatio V
      hInitial hDiagonal he hw
  constructor
  · have hw := (rareReturn_outer_boundary_transfer E hB C hOff hComm hd hv).1
    have hz := transfer U hInit hDiag (show 0 < (3/2)*d by positivity) hw
    simpa only [show 2*((3/2)*d) = 3*d by ring, LinearIsometryEquiv.trans_apply] using hz
  · have hw := transfer U.symm (fun w => outer_fixed_inverse U (hInit w))
      (fun j => outer_projection_commutes_inverse E (rareReturn_outerDyadicSlab B j) U (hDiag j)) hd hv
    have hz := (rareReturn_outer_boundary_transfer E hB C hOff hComm
      (show 0 < 2*d by positivity) hw).2
    simpa only [show (3/2)*(2*d) = 3*d by ring,
      LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply] using hz

private theorem outer_annulus_of_inverse_transfer (E : Spectrum H) (U : Unitary H H)
    {r : ℝ} (hr : 0 < r)
    (hOut : ∀ d > (0 : ℝ), ∀ v, E.P (Iic d) v = v →
      E.P (Iic (r*d)) (U v) = U v)
    (hBack : ∀ d > (0 : ℝ), ∀ v, E.P (Iic d) v = v →
      E.P (Iic (r*d)) (U.symm v) = U.symm v)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {v : H.E} (hv : E.P (Icc a b) v = v) :
    E.P (Icc (a/r) (r*b)) (U v) = U v := by
  have h₀ {d : ℝ} (hd : 0 < d) (hlt : r*d < a) : E.P (Iic d) (U v) = 0 := by
    let P := E.P (Iic d)
    apply ext_inner_left ℂ
    intro z
    have hP : P (P z) = P z :=
      outer_projection_of_subset E measurableSet_Iic measurableSet_Iic Subset.rfl z
    have hw := hBack d hd (P z) hP
    have hz : E.P (Icc a b) (U.symm (P z)) = 0 := by
      nth_rw 1 [← hw]
      change (E.P (Icc a b) * E.P (Iic (r*d))) (U.symm (P z)) = 0
      rw [← E.inter _ _ measurableSet_Icc measurableSet_Iic,
        show Icc a b ∩ Iic (r*d) = ∅ from
          eq_empty_iff_forall_notMem.mpr (fun _ hx => hlt.not_ge (hx.1.1.trans hx.2))]
      exact (lawZero E MeasurableSet.empty _).mp measure_empty
    change ⟪z, P (U v)⟫_ℂ = _
    calc
      _ = ⟪P z, U v⟫_ℂ := by
        rw [← P.adjoint_inner_left, show P.adjoint = P from (E.symm _ measurableSet_Iic).adjoint_eq]
      _ = ⟪U.symm (P z), v⟫_ℂ := by rw [U.symm.inner_map_eq_flip,
        LinearIsometryEquiv.symm_symm]
      _ = ⟪E.P (Icc a b) (U.symm (P z)), v⟫_ℂ := by
        conv_lhs => rw [← hv]
        rw [← ContinuousLinearMap.adjoint_inner_left, (E.symm _ measurableSet_Icc).adjoint_eq]
      _ = _ := by rw [hz, inner_zero_left, inner_zero_right]
  let Q := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < a/r}
  have hUnion : Iio (a/r) = ⋃ q : Q, Iic (q.1 : ℝ) := by
    ext e
    simp only [mem_Iio, mem_iUnion, mem_Iic]
    refine ⟨fun he => ?_, fun ⟨q, hq⟩ => hq.trans_lt q.2.2⟩
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (max_lt he (div_pos ha hr))
    exact ⟨⟨q, (le_max_right e 0).trans_lt hq₁, hq₂⟩, (le_max_left e 0).trans hq₁.le⟩
  have hBelow : E.P (Iio (a/r)) (U v) = 0 := by
    rw [hUnion]
    apply (lawZero E (MeasurableSet.iUnion fun _ => measurableSet_Iic) _).mp
    apply measure_iUnion_null
    intro q
    exact (lawZero E measurableSet_Iic _).mpr (h₀ q.2.1
      (by simpa only [mul_comm r] using (lt_div_iff₀ hr).mp q.2.2))
  have hFloor : E.P (Ici (a/r)) (U v) = U v := by
    simpa only [hBelow, zero_add, compl_Iio] using
      outer_projection_compl E (measurableSet_Iio : MeasurableSet (Iio (a/r))) (U v)
  have hCeil : E.P (Iic b) v = v := by
    calc
      _ = E.P (Iic b) (E.P (Icc a b) v) := congrArg (E.P (Iic b)) hv.symm
      _ = _ := (outer_projection_of_subset E measurableSet_Icc measurableSet_Iic
        (fun _ he => he.2) v).trans hv
  calc
    E.P (Icc (a/r) (r*b)) (U v) = E.P (Ici (a/r)) (E.P (Iic (r*b)) (U v)) := by
      have h := E.inter (Ici (a/r)) (Iic (r*b)) measurableSet_Ici measurableSet_Iic
      exact DFunLike.congr_fun h (U v)
    _ = U v := by rw [hOut b (ha.trans_le hab) v hCeil, hFloor]

/-- Exact support on both edges of the annulus, for the same correction
and its inverse. No regularity of the endpoint spectral measures is
required. -/
theorem rareReturn_outer_dyadic_annulus (E : Spectrum H) {B : ℝ} (hB : 0 < B)
    (U C : Unitary H H)
    (hInit : ∀ v, U (E.P (Iio B) v) = E.P (Iio B) v)
    (hDiag : ∀ j v, E.P (rareReturn_outerDyadicSlab B j) (U v) =
      U (E.P (rareReturn_outerDyadicSlab B j) v))
    (hOff : ∀ v, C (E.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
      E.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hComm : ∀ j v, E.P (rareReturn_outerDyadicBoundaryWindow B j) (C v) =
      C (E.P (rareReturn_outerDyadicBoundaryWindow B j) v))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {v : H.E} (hv : E.P (Icc a b) v = v) :
    let V := C.trans U
    E.P (Icc (a/3) (3*b)) (V v) = V v ∧
      E.P (Icc (a/3) (3*b)) (V.symm v) = V.symm v := by
  intro V
  have hBoth (d : ℝ) (hd : 0 < d) (w : H.E) (hw : E.P (Iic d) w = w) :=
    rareReturn_outer_dyadic_transfer E hB U C hInit hDiag hOff hComm hd hw
  have hF d hd w hw : E.P (Iic (3*d)) (V w) = V w := (hBoth d hd w hw).1
  have hB' d hd w hw : E.P (Iic (3*d)) (V.symm w) = V.symm w := (hBoth d hd w hw).2
  exact ⟨outer_annulus_of_inverse_transfer E V (by norm_num) hF hB' ha hab hv,
    outer_annulus_of_inverse_transfer E V.symm (by norm_num) hB'
      (by simpa only [LinearIsometryEquiv.symm_symm] using hF) ha hab hv⟩

/-- The low laboratory floor and both graph controls follow for the
same ordered dyadic factor. The complement identity comes from the
original boundary correction. -/
theorem rareReturn_outer_dyadic_graphs (E : Spectrum H) (hE : E.nonnegative)
    {B : ℝ} (hB : 0 < B) (U C : Unitary H H)
    (hInit : ∀ v, U (E.P (Iio B) v) = E.P (Iio B) v)
    (hDiag : ∀ j v, E.P (rareReturn_outerDyadicSlab B j) (U v) =
      U (E.P (rareReturn_outerDyadicSlab B j) v))
    (hOff : ∀ v, C (E.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
      E.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hComm : ∀ j v, E.P (rareReturn_outerDyadicBoundaryWindow B j) (C v) =
      C (E.P (rareReturn_outerDyadicBoundaryWindow B j) v)) :
    let V := C.trans U
    (∀ v, E.P (Iic (B/2)) v = v → V v = v ∧ V.symm v = v) ∧
      GraphControl E V ∧ GraphControl E V.symm := by
  intro V
  have hTransfer (d : ℝ) (hd : 0 < d) (v : H.E) (hv : E.P (Iic d) v = v) :=
    rareReturn_outer_dyadic_transfer E hB U C hInit hDiag hOff hComm hd hv
  refine ⟨?_, rareReturn_outer_graphControl_of_transfer E hE V (by norm_num)
    (fun d hd v hv => (hTransfer d hd v hv).1),
    rareReturn_outer_graphControl_of_transfer E hE V.symm (by norm_num)
    (fun d hd v hv => (hTransfer d hd v hv).2)⟩
  intro v hv
  let J := rareReturn_outerDyadicBoundaryWindow B
  let D := ⋃ j, J j
  obtain ⟨hJ, _, hFloor, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hD : MeasurableSet D := MeasurableSet.iUnion hJ
  have hSub : Iic (B/2) ⊆ Dᶜ := by
    intro e he hd
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hd
    have he' : e ≤ B/2 := he
    have hj' : 4*B/5 ≤ e := hFloor j hj
    linarith
  have hPu : E.P (Iio B) v = v := by
    calc
      _ = E.P (Iio B) (E.P (Iic (B/2)) v) := congrArg (E.P (Iio B)) hv.symm
      _ = _ := (outer_projection_of_subset E measurableSet_Iic measurableSet_Iio
        (fun e (he : e ≤ B/2) => show e < B by linarith) v).trans hv
  have hPc : E.P Dᶜ v = v := by
    calc
      _ = E.P Dᶜ (E.P (Iic (B/2)) v) := congrArg (E.P Dᶜ) hv.symm
      _ = _ := (outer_projection_of_subset E measurableSet_Iic hD.compl hSub v).trans hv
  have hU : U v = v := by simpa only [hPu] using hInit v
  have hC : C v = v := by
    have h : C (E.P Dᶜ v) = E.P Dᶜ v := hOff v
    rwa [hPc] at h
  have hV : V v = v := by simp only [V, LinearIsometryEquiv.trans_apply, hC, hU]
  exact ⟨hV, outer_fixed_inverse V hV⟩

end QG.Scalar.Fields
