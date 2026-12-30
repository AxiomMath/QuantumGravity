import QG.Scalar.Fields.Operators.ClosedFormSpectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-! The Hilbert form domain of square-summable bounded columns. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Recognition Spectral

variable {H : Hilbert}

private theorem hasSum_option {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    [ContinuousAdd A] (f : Option ℕ → A) {a : A} (h : HasSum (fun j => f (some j)) a) :
    HasSum f (f none + a) := by
  let e : ℕ ⊕ Unit ≃ Option ℕ := (Equiv.optionEquivSumPUnit ℕ).symm
  apply e.hasSum_iff.mp
  rw [add_comm]
  exact h.sum (hasSum_unique (fun _ : Unit => f none))

/-- The closed graph of the columns, with coordinate `none` holding the original vector. -/
def closedColumns (U : ℕ → Op H) : ClosedSubmodule ℂ (lp (fun _ : Option ℕ => H.E) 2) where
  carrier := {v | ∀ j : ℕ, v (some j) = U j (v none)}
  zero_mem' j := (map_zero (U j)).symm
  add_mem' {v w} hv hw j := by
    change v (some j) + w (some j) = U j (v none + w none)
    rw [map_add, hv j, hw j]
  smul_mem' c v hv j := by
    change c • v (some j) = U j (c • v none)
    rw [map_smul, hv j]
  isClosed' := by
    change IsClosed {v : lp (fun _ : Option ℕ => H.E) 2 | ∀ j : ℕ, v (some j) = U j (v none)}
    rw [Set.ofPred_forall]
    let eval := lp.evalCLM ℂ (fun _ : Option ℕ => H.E) 2
    exact isClosed_iInter fun j => isClosed_eq (eval (some j)).continuous
      ((U j).continuous.comp (eval none).continuous)

/-- Evaluation at the original vector in the closed column graph. -/
def closedColumnsInclusion (U : ℕ → Op H) : closedColumns U →L[ℂ] H.E :=
  (lp.evalCLM ℂ (fun _ : Option ℕ => H.E) 2 none).comp (closedColumns U).toSubmodule.subtypeL

theorem closedColumnsInclusion_norm_le (U : ℕ → Op H) (v : closedColumns U) :
    ‖closedColumnsInclusion U v‖ ≤ ‖v‖ :=
  lp.norm_apply_le_norm (by norm_num) v.val none

theorem closedColumns_coord (U : ℕ → Op H) (v : closedColumns U) (j : ℕ) :
    v.val (some j) = U j (closedColumnsInclusion U v) :=
  v.property j

theorem closedColumnsInclusion_injective (U : ℕ → Op H) :
    Function.Injective (closedColumnsInclusion U) := by
  intro v w hvw
  apply Subtype.ext
  apply lp.ext
  funext j
  cases j with
  | none => exact hvw
  | some j => rw [closedColumns_coord, closedColumns_coord, hvw]

/-- The canonical graph vector above a square-summable column input. -/
def closedColumnsLift (U : ℕ → Op H) (x : H.E) (hx : Summable (fun j => ‖U j x‖ ^ 2)) :
    closedColumns U := by
  let f : Option ℕ → H.E := fun j => j.elim x (fun k => U k x)
  have hf : Memℓp f 2 := memℓp_gen (by
    simpa using (hasSum_option (fun j => ‖f j‖ ^ 2) hx.hasSum).summable)
  exact ⟨⟨f, hf⟩, fun _ => rfl⟩

@[simp] theorem closedColumnsInclusion_lift (U : ℕ → Op H) (x : H.E)
    (hx : Summable (fun j => ‖U j x‖ ^ 2)) :
    closedColumnsInclusion U (closedColumnsLift U x hx) = x := rfl

theorem closedColumns_summable (U : ℕ → Op H) (v : closedColumns U) :
    Summable (fun j => ‖U j (closedColumnsInclusion U v)‖ ^ 2) := by
  have hs := ((lp.memℓp v.val).summable (by norm_num)).comp_injective
    (Option.some_injective ℕ)
  simpa only [Function.comp_def, closedColumns_coord, ENNReal.toReal_ofNat, Real.rpow_two]
    using hs

theorem closedColumns_norm_sq (U : ℕ → Op H) (v : closedColumns U) :
    ‖v‖ ^ 2 = ‖closedColumnsInclusion U v‖ ^ 2 +
      ∑' j, ‖U j (closedColumnsInclusion U v)‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num) v.val
  norm_num at h
  change ‖v.val‖ ^ 2 = _
  rw [h]
  have hs : HasSum (fun j : ℕ => ‖v.val (some j)‖ ^ 2)
      (∑' j, ‖U j (closedColumnsInclusion U v)‖ ^ 2) := by
    simpa only [closedColumns_coord] using (closedColumns_summable U v).hasSum
  exact (hasSum_option (fun j => ‖v.val j‖ ^ 2) hs).tsum_eq

theorem closedColumns_inner (U : ℕ → Op H) (v w : closedColumns U) :
    ⟪v, w⟫_ℂ = ⟪closedColumnsInclusion U v, closedColumnsInclusion U w⟫_ℂ +
      ∑' j, ⟪U j (closedColumnsInclusion U v), U j (closedColumnsInclusion U w)⟫_ℂ := by
  change ⟪v.val, w.val⟫_ℂ = ⟪v.val none, w.val none⟫_ℂ +
    ∑' j, ⟪U j (closedColumnsInclusion U v), U j (closedColumnsInclusion U w)⟫_ℂ
  rw [lp.inner_eq_tsum]
  have hs : Summable (fun j : ℕ => ⟪v.val (some j), w.val (some j)⟫_ℂ) :=
    (lp.summable_inner (𝕜 := ℂ) v.val w.val).comp_injective (Option.some_injective ℕ)
  simpa only [closedColumns_coord] using
    (hasSum_option (fun j => ⟪v.val j, w.val j⟫_ℂ) hs.hasSum).tsum_eq

theorem closedColumnsLift_norm_sq (U : ℕ → Op H) (x : H.E)
    (hx : Summable (fun j => ‖U j x‖ ^ 2)) :
    ‖closedColumnsLift U x hx‖ ^ 2 = ‖x‖ ^ 2 + ∑' j, ‖U j x‖ ^ 2 := by
  simpa only [closedColumnsInclusion_lift] using closedColumns_norm_sq U (closedColumnsLift U x hx)

theorem closedColumns_range_iff (U : ℕ → Op H) (x : H.E) :
    x ∈ (closedColumnsInclusion U).range ↔ Summable (fun j => ‖U j x‖ ^ 2) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact closedColumns_summable U v
  · intro hx
    exact ⟨closedColumnsLift U x hx, closedColumnsInclusion_lift U x hx⟩

theorem closedColumns_denseRange (U : ℕ → Op H) {D : Set H.E} (hd : Dense D)
    (hD : ∀ x ∈ D, Summable (fun j => ‖U j x‖ ^ 2)) :
    DenseRange (closedColumnsInclusion U) :=
  hd.mono fun x hx => (closedColumns_range_iff U x).mpr (hD x hx)

/-- A bounded coercive Riesz map on a Hilbert form domain has a positive
spectral realization on the ambient space. Self-adjoint intertwiners
commuting with the Riesz map commute with the spectral events. -/
theorem coerciveEmbeddedFormSpectrum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {J : V →L[ℂ] H.E} (hi : Function.Injective J) (hd : DenseRange J)
    (Q : V →L[ℂ] V) (hQ : IsSelfAdjoint Q) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x : V, c * ‖x‖ ^ 2 ≤ (⟪x, Q x⟫_ℂ).re) :
    ∃ S : Spectrum H, S.nonnegative ∧ S.root.domain = J.range ∧
      (∀ x y b, S.form (J x) (J y) b ↔ ⟪x, Q y⟫_ℂ = b) ∧
      (∀ x y, Graph S.operator (J x) y ↔ Q x = J.adjoint y) ∧
      ∀ (D : Op H) (E : V →L[ℂ] V), IsSelfAdjoint D → IsSelfAdjoint E →
        D.comp J = J.comp E → Commute E Q →
        ∀ s : Set ℝ, MeasurableSet s → Commute D (S.P s) := by
  have hleft (x : V) : ⟪Q x, x⟫_ℂ = ⟪x, Q x⟫_ℂ := hQ.isSymmetric x x
  have hpos : 0 ≤ Q := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hQ, fun x => ?_⟩
    change 0 ≤ (⟪Q x, x⟫_ℂ).re
    rw [hleft]
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hcoer x)
  have hQu : IsUnit Q := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map Q
      (c := ⟨c, hc.le⟩) (by exact_mod_cast hc) fun x => ?_
    change ‖x‖ ^ 2 * c ≤ ‖⟪Q x, x⟫_ℂ‖
    rw [mul_comm, hleft]
    exact (hcoer x).trans (Complex.re_le_norm _)
  obtain ⟨U, hU⟩ := (CFC.isUnit_sqrt_iff Q hpos).mpr hQu
  let L : V →L[ℂ] V := U
  let M : V →L[ℂ] V := ↑U⁻¹
  have hL : L = CFC.sqrt Q := hU
  have hLa : IsSelfAdjoint L := by
    rw [hL]
    exact (CFC.sqrt_nonneg Q).isSelfAdjoint
  have hMa : M.adjoint = M := by
    have hstar : star U = U := Units.ext hLa.star_eq
    change star (↑U⁻¹ : V →L[ℂ] V) = ↑U⁻¹
    rw [← Units.coe_star_inv, hstar]
  have hML (x : V) : M (L x) = x := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      congrArg (fun R : V →L[ℂ] V => R x) (Units.inv_mul U)
  have hLM (x : V) : L (M x) = x := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      congrArg (fun R : V →L[ℂ] V => R x) (Units.mul_inv U)
  have hLL (x : V) : L (L x) = Q x := by
    have hsq : L * L = Q := hL.symm ▸ CFC.sqrt_mul_sqrt_self Q hpos
    simpa only [mul_apply_eq_comp] using congrArg (fun R : V →L[ℂ] V => R x) hsq
  let K := J.comp M
  have hKx (x : V) : K (L x) = J x := by
    change J (M (L x)) = J x
    rw [hML]
  have hKr : K.range = J.range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨M y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨L y, hKx y⟩
  have hKi : Function.Injective K := hi.comp (Function.LeftInverse.injective hLM)
  have hKd : DenseRange K := by
    change Dense (K.range : Set H.E)
    rwa [hKr]
  have hKa : K.adjoint = M.comp J.adjoint := by
    change (J.comp M).adjoint = _
    rw [ContinuousLinearMap.adjoint_comp, hMa]
  obtain ⟨S, he, hnonneg, hdom, hform, hcomm⟩ := closedFormSpectrum hKi hKd
  refine ⟨S, hnonneg, hdom.trans hKr, ?_, ?_, ?_⟩
  · intro x y b
    rw [← hKx x, ← hKx y, hform, ← L.adjoint_inner_right, hLa.adjoint_eq, hLL]
  · intro x y
    rw [he, formOperator_graph_eq K hKd, hKa]
    change J (M (M (J.adjoint y))) = J x ↔ _
    rw [hi.eq_iff]
    constructor
    · intro h
      have hh := congrArg (fun t => L (L t)) h
      simpa only [hLM, hLL] using hh.symm
    · intro h
      rw [← h, ← hLL, hML, hML]
  · intro D E hD hE hDE hEQ
    have hEL : Commute E L := by
      rw [hL, CFC.sqrt_eq_cfc]
      exact (hEQ.symm.cfc_nnreal NNReal.sqrt).symm
    have hEM : Commute E M := hEL.units_inv_right
    have hDK : D.comp K = K.comp E := by
      change D.comp (J.comp M) = (J.comp M).comp E
      rw [← ContinuousLinearMap.comp_assoc, hDE, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc]
      exact congrArg (fun F : V →L[ℂ] V => J.comp F) hEM.eq
    have hDKa : K.adjoint.comp D = E.comp K.adjoint := by
      have ha := congrArg ContinuousLinearMap.adjoint hDK
      simpa only [ContinuousLinearMap.adjoint_comp, hD.adjoint_eq, hE.adjoint_eq] using ha
    apply hcomm D
    change D.comp (K.comp K.adjoint) = (K.comp K.adjoint).comp D
    rw [← ContinuousLinearMap.comp_assoc, hDK, ContinuousLinearMap.comp_assoc,
      ← hDKa, ← ContinuousLinearMap.comp_assoc]

/-- Realize a coercive bounded perturbation of the column graph form. -/
theorem closedColumnsSpectrum (U : ℕ → Op H) {D : Set H.E} (hd : Dense D)
    (hD : ∀ x ∈ D, Summable (fun j => ‖U j x‖ ^ 2))
    (Q : closedColumns U →L[ℂ] closedColumns U) (hQ : IsSelfAdjoint Q) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x : closedColumns U, c * ‖x‖ ^ 2 ≤ (⟪x, Q x⟫_ℂ).re) :
    let J := closedColumnsInclusion U
    ∃ S : Spectrum H, S.nonnegative ∧ S.root.domain = J.range ∧
      (∀ x y b, S.form (J x) (J y) b ↔ ⟪x, Q y⟫_ℂ = b) ∧
      (∀ x y, Graph S.operator (J x) y ↔ Q x = J.adjoint y) ∧
      ∀ (P : Op H) (E : closedColumns U →L[ℂ] closedColumns U),
        IsSelfAdjoint P → IsSelfAdjoint E → P.comp J = J.comp E → Commute E Q →
        ∀ s : Set ℝ, MeasurableSet s → Commute P (S.P s) :=
  coerciveEmbeddedFormSpectrum (closedColumnsInclusion_injective U)
    (closedColumns_denseRange U hd hD) Q hQ hc hcoer

/-- The shifted column form plus a Hermitian perturbation whose lower relative bound is
strictly below one. Its pairing includes the ambient inner product. -/
theorem closedColumnsPerturbedSpectrum (U : ℕ → Op H) {D : Set H.E} (hd : Dense D)
    (hD : ∀ x ∈ D, Summable (fun j => ‖U j x‖ ^ 2))
    (B : closedColumns U →L[ℂ] closedColumns U) (hB : IsSelfAdjoint B) {a : ℝ} (ha : a < 1)
    (hbound : ∀ x : closedColumns U, -(a * ‖x‖ ^ 2) ≤ (⟪x, B x⟫_ℂ).re) :
    let J := closedColumnsInclusion U
    ∃ S : Spectrum H, S.nonnegative ∧ S.root.domain = J.range ∧
      (∀ x y b, S.form (J x) (J y) b ↔
        ⟪J x, J y⟫_ℂ + (∑' j, ⟪U j (J x), U j (J y)⟫_ℂ) + ⟪x, B y⟫_ℂ = b) ∧
      (∀ x y, Graph S.operator (J x) y ↔ x + B x = J.adjoint y) ∧
      ∀ (P : Op H) (E : closedColumns U →L[ℂ] closedColumns U),
        IsSelfAdjoint P → IsSelfAdjoint E → P.comp J = J.comp E → Commute E B →
        ∀ s : Set ℝ, MeasurableSet s → Commute P (S.P s) := by
  let Q : closedColumns U →L[ℂ] closedColumns U := 1 + B
  have hQa (x : closedColumns U) : Q x = x + B x := rfl
  have hQ : IsSelfAdjoint Q := by
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff Q Q).mpr
    intro x y
    rw [hQa, hQa, inner_add_left, inner_add_right]
    exact congrArg (⟪x, y⟫_ℂ + ·) (hB.isSymmetric x y)
  have hcoer (x : closedColumns U) : (1 - a) * ‖x‖ ^ 2 ≤ (⟪x, Q x⟫_ℂ).re := by
    have hx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [hQa, inner_add_right, Complex.add_re, hx]
    nlinarith only [hbound x]
  obtain ⟨S, hn, hdom, hform, hgraph, hcomm⟩ :=
    closedColumnsSpectrum U hd hD Q hQ (sub_pos.mpr ha) hcoer
  refine ⟨S, hn, hdom, ?_, ?_, ?_⟩
  · intro x y b
    rw [hform, hQa, inner_add_right, closedColumns_inner U x y]
  · intro x y
    rw [hgraph, hQa]
  · intro P E hP hE hPE hEB
    apply hcomm P E hP hE hPE
    apply ContinuousLinearMap.ext
    intro x
    change E (Q x) = Q (E x)
    rw [hQa, hQa, map_add]
    exact congrArg (E x + ·) (DFunLike.congr_fun hEB.eq x)

end QG.Scalar.Fields
