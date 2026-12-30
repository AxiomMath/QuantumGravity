import QG.Scalar.Fields.Operators.ClosedColumns
import QG.Scalar.Fields.Operators.UnshiftForm

/-! Realization of a relatively bounded difference of column forms on an initial projection. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Recognition Spectral

variable {H : Hilbert}

private theorem exists_column_map (U V : ℕ → Op H) {a : ℝ} (ha : 0 ≤ a)
    (hV : ∀ x : closedColumns U,
      Summable (fun j => ‖V j (closedColumnsInclusion U x)‖ ^ 2) ∧
        (∑' j, ‖V j (closedColumnsInclusion U x)‖ ^ 2) ≤ a * ‖x‖ ^ 2) :
    ∃ D : closedColumns U →L[ℂ] lp (fun _ : ℕ => H.E) 2,
      (∀ x j, D x j = V j (closedColumnsInclusion U x)) ∧
      ∀ x, ‖D x‖ ^ 2 = ∑' j, ‖V j (closedColumnsInclusion U x)‖ ^ 2 := by
  let f (x : closedColumns U) : lp (fun _ : ℕ => H.E) 2 :=
    ⟨fun j => V j (closedColumnsInclusion U x), memℓp_gen (by simpa using (hV x).1)⟩
  let L : closedColumns U →ₗ[ℂ] lp (fun _ : ℕ => H.E) 2 :=
    { toFun := f
      map_add' := fun x y => lp.ext (funext fun j => map_add ((V j).comp
        (closedColumnsInclusion U)) x y)
      map_smul' := fun c x => lp.ext (funext fun j => map_smul ((V j).comp
        (closedColumnsInclusion U)) c x) }
  have hnorm (x : closedColumns U) : ‖L x‖ ^ 2 = ∑' j, ‖V j (closedColumnsInclusion U x)‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num) (L x)
    norm_num at h
    exact h
  have hL (x : closedColumns U) : ‖L x‖ ≤ Real.sqrt a * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [hnorm, mul_pow, Real.sq_sqrt ha]
    exact (hV x).2
  exact ⟨L.mkContinuous (Real.sqrt a) hL, fun _ _ => rfl, hnorm⟩

private theorem exists_closedColumns_projection (U : ℕ → Op H) (P : Op H)
    (hP : IsSelfAdjoint P) (hU : ∀ j, U j * P = U j) :
    let J := closedColumnsInclusion U
    ∃ E : closedColumns U →L[ℂ] closedColumns U, IsSelfAdjoint E ∧ P.comp J = J.comp E := by
  let J := closedColumnsInclusion U
  let single := lp.singleContinuousLinearMap ℂ (fun _ : Option ℕ => H.E) 2 none
  let F := (closedColumns U).toSubmodule.subtypeL + single.comp ((P - 1).comp J)
  have hnone (x : closedColumns U) : F x none = P (J x) := by
    change x.val none + (lp.single (E := fun _ : Option ℕ => H.E) 2 none ((P - 1) (J x))) none = _
    rw [lp.single_apply_self]
    change J x + (P (J x) - J x) = P (J x)
    abel
  have hsome (x : closedColumns U) (j : ℕ) : F x (some j) = x.val (some j) := by
    change x.val (some j) + (lp.single (E := fun _ : Option ℕ => H.E) 2 none ((P - 1) (J x))) (some j) = _
    rw [lp.single_apply_ne _ _ _ (Option.some_ne_none j), add_zero]
  have hUapply (j : ℕ) (x : H.E) : U j (P x) = U j x :=
    DFunLike.congr_fun (hU j) x
  let E : closedColumns U →L[ℂ] closedColumns U :=
    F.codRestrict (closedColumns U).toSubmodule fun x j => by
      rw [hsome, hnone, hUapply, closedColumns_coord]
  have hEJ (x : closedColumns U) : J (E x) = P (J x) := hnone x
  refine ⟨E, ?_, ContinuousLinearMap.ext fun x => (hEJ x).symm⟩
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff E E).mpr
  intro x y
  rw [closedColumns_inner U (E x) y, closedColumns_inner U x (E y)]
  simp only [show ∀ z, closedColumnsInclusion U (E z) = P (closedColumnsInclusion U z) from hEJ,
    hUapply]
  exact congrArg (fun t => t + _) (hP.isSymmetric (J x) (J y))

/-- A relative bound for the negative columns gives an unshifted positive spectrum for
the difference of the two column forms. The orthogonal complement of the initial
projection belongs to its zero energy event. -/
theorem projectedColumnsSpectrum (U V : ℕ → Op H) (P : Op H) (hP : IsSelfAdjoint P)
    (hPP : IsIdempotentElem P) (hUP : ∀ j, U j * P = U j) (hVP : ∀ j, V j * P = V j)
    (hd : Dense {v : H.E | Summable (fun j => ‖U j v‖ ^ 2)}) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1)
    (hV : ∀ v : H.E, Summable (fun j => ‖U j v‖ ^ 2) →
      Summable (fun j => ‖V j v‖ ^ 2) ∧
        (∑' j, ‖V j v‖ ^ 2) ≤ a * ∑' j, ‖U j v‖ ^ 2) :
    ∃ C : Spectrum H, C.nonnegative ∧
      (∀ v : H.E, v ∈ C.root.domain ↔ Summable (fun j => ‖U j v‖ ^ 2)) ∧
      (∀ v ∈ C.root.domain, rawMean C v = (∑' j, ‖U j v‖ ^ 2) - ∑' j, ‖V j v‖ ^ 2) ∧
      (∀ s : Set ℝ, MeasurableSet s → Commute P (C.P s)) ∧
      C.P {0} * (1 - P) = 1 - P ∧
      ∀ v w, Graph C.root v w → ‖w‖ ^ 2 ≤ ∑' j, ‖U j v‖ ^ 2 := by
  let J := closedColumnsInclusion U
  have hVb (x : closedColumns U) :
      Summable (fun j => ‖V j (J x)‖ ^ 2) ∧
        (∑' j, ‖V j (J x)‖ ^ 2) ≤ a * ‖x‖ ^ 2 := by
    obtain ⟨hs, hb⟩ := hV (J x) (closedColumns_summable U x)
    refine ⟨hs, hb.trans (mul_le_mul_of_nonneg_left ?_ ha)⟩
    rw [closedColumns_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨D, hDcoord, hDnorm⟩ := exists_column_map U V ha hVb
  let B : closedColumns U →L[ℂ] closedColumns U := -(D.adjoint.comp D)
  let Q : closedColumns U →L[ℂ] closedColumns U := 1 + B
  have hQa (x : closedColumns U) : Q x = x - D.adjoint (D x) := by
    change x + -(D.adjoint (D x)) = _
    rw [sub_eq_add_neg]
  have hQpair (x y : closedColumns U) : ⟪x, Q y⟫_ℂ = ⟪x, y⟫_ℂ - ⟪D x, D y⟫_ℂ := by
    rw [hQa, inner_sub_right, D.adjoint_inner_right]
  have hQ : IsSelfAdjoint Q := by
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff Q Q).mpr
    intro x y
    rw [hQpair, hQa, inner_sub_left, D.adjoint_inner_left]
  have hQdiag (x : closedColumns U) : (⟪x, Q x⟫_ℂ).re = ‖x‖ ^ 2 - ‖D x‖ ^ 2 := by
    have hx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    have hDx : (⟪D x, D x⟫_ℂ).re = ‖D x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (D x)).symm
    rw [hQpair, Complex.sub_re, hx, hDx]
  have hcoer (x : closedColumns U) : (1 - a) * ‖x‖ ^ 2 ≤ (⟪x, Q x⟫_ℂ).re := by
    rw [hQdiag, hDnorm]
    nlinarith only [(hVb x).2]
  obtain ⟨S, hS, hSdom, hform, hgraph, hcomm⟩ :=
    closedColumnsSpectrum U hd (fun _ hx => hx) Q hQ (sub_pos.mpr ha₁) hcoer
  have hSmean (x : closedColumns U) :
      rawMean S (J x) = ‖J x‖ ^ 2 + (∑' j, ‖U j (J x)‖ ^ 2) - ∑' j, ‖V j (J x)‖ ^ 2 := by
    have hx : J x ∈ S.root.domain := hSdom.symm ▸ ⟨x, rfl⟩
    let y := S.root ⟨J x, hx⟩
    have hy : Graph S.root (J x) y := ⟨hx, rfl⟩
    have hf : S.form (J x) (J x) ⟪y, y⟫_ℂ := ⟨y, y, hy, hy, rfl⟩
    have he := congrArg Complex.re ((hform x x _).mp hf)
    have hyre : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
    rw [hQdiag, hyre, rootMoment hS hy, hDnorm, closedColumns_norm_sq] at he
    exact he.symm
  have hlower (v : H.E) (hv : v ∈ S.root.domain) : ‖v‖ ^ 2 ≤ rawMean S v := by
    rw [hSdom] at hv
    obtain ⟨x, rfl⟩ := hv
    obtain ⟨_, hb⟩ := hV (J x) (closedColumns_summable U x)
    have hpos : 0 ≤ ∑' j, ‖U j (J x)‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    change ‖J x‖ ^ 2 ≤ rawMean S (J x)
    rw [hSmean x]
    linarith only [hb, mul_le_of_le_one_left hpos ha₁.le]
  let C := unshiftFormSpectrum S
  have hC : C.nonnegative := unshiftFormSpectrum_nonnegative S hS hlower
  have hCdom : C.root.domain = J.range := (unshiftFormSpectrum_root_domain S hS hC).trans hSdom
  have hCmean (v : H.E) (hv : v ∈ C.root.domain) :
      rawMean C v = (∑' j, ‖U j v‖ ^ 2) - ∑' j, ‖V j v‖ ^ 2 := by
    have hvS := (unshiftFormSpectrum_root_domain S hS hC) ▸ hv
    rw [hCdom] at hv
    obtain ⟨x, rfl⟩ := hv
    change rawMean (unshiftFormSpectrum S) (J x) =
      (∑' j, ‖U j (J x)‖ ^ 2) - ∑' j, ‖V j (J x)‖ ^ 2
    rw [unshiftFormSpectrum_rawMean S hS (v := J x) hvS, hSmean x]
    abel
  obtain ⟨E, hE, hPJ⟩ := exists_closedColumns_projection U P hP hUP
  have hEJ (x : closedColumns U) : J (E x) = P (J x) := DFunLike.congr_fun hPJ.symm x
  have hDE : D.comp E = D := by
    apply ContinuousLinearMap.ext
    intro x
    change D (E x) = D x
    apply lp.ext
    funext j
    rw [hDcoord, hDcoord, show closedColumnsInclusion U (E x) = P (J x) from hEJ x]
    exact DFunLike.congr_fun (hVP j) (J x)
  have hED : E.comp D.adjoint = D.adjoint := by
    have he := congrArg ContinuousLinearMap.adjoint hDE
    simpa only [ContinuousLinearMap.adjoint_comp, hE.adjoint_eq] using he
  have hEQ : Commute E Q := by
    apply ContinuousLinearMap.ext
    intro x
    change E (Q x) = Q (E x)
    rw [hQa, hQa, map_sub]
    exact congrArg (E x - ·) ((DFunLike.congr_fun hED (D x)).trans
      (congrArg D.adjoint (DFunLike.congr_fun hDE x).symm))
  have hPoff (v : H.E) : P ((1 - P) v) = 0 := by
    change P (v - P v) = 0
    rw [map_sub, show P (P v) = P v from DFunLike.congr_fun hPP v, sub_self]
  have hUoff (v : H.E) (j : ℕ) : U j ((1 - P) v) = 0 := by
    rw [← show U j (P ((1 - P) v)) = _ from DFunLike.congr_fun (hUP j) ((1 - P) v),
      hPoff, map_zero]
  have hVoff (v : H.E) (j : ℕ) : V j ((1 - P) v) = 0 := by
    rw [← show V j (P ((1 - P) v)) = _ from DFunLike.congr_fun (hVP j) ((1 - P) v),
      hPoff, map_zero]
  refine ⟨C, hC, ?_, hCmean, ?_, ?_, ?_⟩
  · intro v
    rw [hCdom, closedColumns_range_iff]
  · exact unshiftFormSpectrum_event_commute S P (hcomm P E hP hE hPJ hEQ)
  · apply ContinuousLinearMap.ext
    intro v
    change C.P {0} ((1 - P) v) = (1 - P) v
    let x := closedColumnsLift U ((1 - P) v) (by simp only [hUoff, norm_zero, zero_pow two_ne_zero,
      summable_zero])
    have hx : J x = (1 - P) v := rfl
    have hd0 : D x = 0 := by
      apply lp.ext
      funext j
      rw [hDcoord, show closedColumnsInclusion U x = (1 - P) v from hx, hVoff]
      rfl
    have hJx : x = J.adjoint ((1 - P) v) := by
      apply ext_inner_left ℂ
      intro y
      rw [J.adjoint_inner_right, closedColumns_inner U y x,
        show closedColumnsInclusion U x = (1 - P) v from hx]
      simp only [hUoff, inner_zero_right, tsum_zero, add_zero]
      rfl
    have hQx : Q x = x := by rw [hQa x, hd0, map_zero, sub_zero]
    have hg : Graph S.operator (J x) (J x) := by
      apply (hgraph x (J x)).mpr
      change Q x = J.adjoint (J x)
      rw [hx]
      exact hQx.trans hJx
    apply unshiftFormSpectrum_project_zero S
    simpa only [hx] using hg
  · intro v w h
    rw [rootMoment hC h]
    change rawMean C v ≤ _
    rw [hCmean v h.choose]
    exact sub_le_self _ (tsum_nonneg fun _ => sq_nonneg _)

end QG.Scalar.Fields
