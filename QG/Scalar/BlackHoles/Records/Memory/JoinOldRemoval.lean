import QG.Scalar.BlackHoles.Records.Memory.CappedNumberRemoval
import QG.Scalar.BlackHoles.Records.Memory.JoinOldMemorySections
import QG.Scalar.BlackHoles.Records.Memory.JoinPromptPhaseMean

/-! The ordinary join test on the actual old-memory removal array. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open QG.Scalar.Binding (occupationPrice)

private theorem rotatedCompression_form {H K L : Hilbert} {A : Type} [Fintype A]
    (layout : Iso H K) (includeLabels : Iso L H) (basis : A → L.E) (price : A → ℝ)
    (v : H.E) :
    ⟪v, sandwich layout.toContinuousLinearMap
      (sandwich ((layout.comp includeLabels).toContinuousLinearMap.adjoint)
        (∑ a, (price a : ℂ) • outer (basis a) (basis a))) v⟫_ℂ =
      ∑ a, (price a : ℂ) *
        (⟪basis a, includeLabels.toContinuousLinearMap.adjoint v⟫_ℂ *
          conj ⟪basis a, includeLabels.toContinuousLinearMap.adjoint v⟫_ℂ) := by
  rw [sandwichEntry, sandwichEntry]
  have hadj : (layout.comp includeLabels).toContinuousLinearMap.adjoint (layout.toContinuousLinearMap v) =
      includeLabels.toContinuousLinearMap.adjoint v := by
    change (layout.toContinuousLinearMap.comp includeLabels.toContinuousLinearMap).adjoint
      (layout v) = _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, adjointIso]
  rw [hadj]
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, ScalarModel.outer,
    InnerProductSpace.rankOne_apply]
  exact Finset.sum_congr rfl fun a _ => by
    rw [inner_conj_symm (includeLabels.toContinuousLinearMap.adjoint v) (basis a)]

private theorem capPrice_diagonal_form {I : Type} [Fintype I] (N : ℕ) (T : Op (Register I))
    (w : I → ℂ) (hdiag : ∀ v j, (T v).ofLp j = w j * v.ofLp j)
    (v : (Register (CappedNumberString I N)).E) :
    ⟪v, cappedNumberPrice N T v⟫_ℂ =
      ∑ a : CappedNumberString I N,
        (∑ j, ((a.val j).val : ℂ) * w j) * (v.ofLp a * conj (v.ofLp a)) := by
  rw [cappedNumberPrice_diagonal N T w hdiag]
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, diag, mu, ScalarModel.outer,
    InnerProductSpace.rankOne_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← inner_conj_symm v (ket a)]
  simp only [ket, EuclideanSpace.basisFun_inner]

private theorem cappedNumberPrice_rotated_re {I : Type} [Fintype I]
    (N : ℕ) (U : Unitary (Register I) (Register I)) (T : Op (Register I))
    (z : (Register (CappedNumberString I N)).E) :
    (⟪z, cappedNumberPrice N (isometry U.toLinearIsometry T) z⟫_ℂ).re =
      ∑ a : CappedRemovalIndex I N,
        (⟪U (cappedRemovalColumn N z a), T (U (cappedRemovalColumn N z a))⟫_ℂ).re := by
  rw [cappedNumberPrice_eq_removal_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => congrArg Complex.re ?_
  exact sandwichEntry U.toLinearIsometry.toContinuousLinearMap T _ _

private theorem rotatedRemoval_eq_diagonal {I : Type} [Fintype I]
    (N : ℕ) (U : Unitary (Register I) (Register I)) (T : Op (Register I))
    (w : I → ℂ) (hdiag : ∀ v j, ((isometry U.toLinearIsometry T) v).ofLp j = w j * v.ofLp j)
    (z : (Register (CappedNumberString I N)).E) :
    (∑ a : CappedNumberString I N,
      (∑ j, ((a.val j).val : ℂ) * w j) * (z.ofLp a * conj (z.ofLp a))).re =
      ∑ a : CappedRemovalIndex I N,
        (⟪U (cappedRemovalColumn N z a), T (U (cappedRemovalColumn N z a))⟫_ℂ).re :=
  (congrArg Complex.re (capPrice_diagonal_form N (isometry U.toLinearIsometry T) w hdiag z)).symm.trans
    (cappedNumberPrice_rotated_re N U T z)

private theorem sumFintype_eq {I M : Type} [AddCommMonoid M] (f : I → M) (F G : Fintype I) :
    (∑ a ∈ @Finset.univ I F, f a) = ∑ a ∈ @Finset.univ I G, f a :=
  congrArg (fun e : Fintype I => ∑ a ∈ @Finset.univ I e, f a) (Subsingleton.elim F G)

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private abbrev JoinModes := ↥(joinOnlyPart Q)
private abbrev JoinLabels (V : Run Q r) := ↥(centralFinalCutLabels V (joinOnlyPart Q))
private abbrev JoinCap (V : Run Q r) := CappedNumberString (JoinModes (Q := Q)) V.oldReceipt.cap

private def joinChargedColumn (V : Run Q r) (v : (Register (CutString (joinOnlyPart Q))).E) :
    (Register (JoinLabels V)).E :=
  (labelInclusion (centralFinalCutLabels V (joinOnlyPart Q))).toContinuousLinearMap.adjoint v

/-- Ordinary amplitudes in the actual rotated Gibbs basis on the join. -/
def joinOrdinaryColumn (V : Run Q r)
    (U : Unitary (Register (JoinModes (Q := Q))) (Register (JoinModes (Q := Q))))
    (v : (Register (CutString (joinOnlyPart Q))).E) : (Register (JoinCap V)).E :=
  WithLp.toLp 2 fun a =>
    ⟪joinSpectralBasis V U ((joinNumberEquiv V).symm (Sum.inl a)), joinChargedColumn V v⟫_ℂ

set_option maxHeartbeats 1400000 in
private theorem joinRotatedGibbsDigits_form (V : Run Q r)
    (U : Unitary (Register (JoinModes (Q := Q))) (Register (JoinModes (Q := Q))))
    {ι κ : Type} [Fintype ι] (axes : ι ⊕ κ ≃ JoinModes (Q := Q)) (price : ι → ℝ)
    (flag : ↥(joinCountOverflowLabels V) → ℝ)
    (v : (Register (CutString (joinOnlyPart Q))).E) :
    ⟪v, joinRotatedGibbsDigits V U axes price flag v⟫_ℂ =
      ∑ a : JoinLabels V, (joinGibbsPrice (joinGibbsDigitChart V axes) price flag a : ℂ) *
        (⟪joinSpectralBasis V U a, joinChargedColumn V v⟫_ℂ *
          conj ⟪joinSpectralBasis V U a, joinChargedColumn V v⟫_ℂ) := by
  exact rotatedCompression_form (V.occupiedRead.coords.layout (joinOnlyPart Q)).toLinearIsometry
    (labelInclusion (centralFinalCutLabels V (joinOnlyPart Q))) (joinSpectralBasis V U)
    (joinGibbsPrice (joinGibbsDigitChart V axes) price flag) v

private theorem joinOrdinaryGibbsPrice (V : Run Q r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (axes : ι ⊕ κ ≃ JoinModes (Q := Q)) (price : ι → ℝ)
    (a : JoinCap V) :
    let w (j : JoinModes (Q := Q)) := Sum.elim (fun i => (price i : ℂ)) (fun _ => 0) (axes.symm j)
    (joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => 0)
      ((joinNumberEquiv V).symm (Sum.inl a)) : ℂ) = ∑ j, ((a.val j).val : ℂ) * w j := by
  intro w
  let b := (joinNumberEquiv V).symm (Sum.inl a)
  have hb : cutNumber (joinOnlyPart Q) b.val ≤ V.oldReceipt.cap := a.property
  have hvalue (j : JoinModes (Q := Q)) : (b.val j).val = (a.val j).val := rfl
  change (joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => 0) b : ℂ) = _
  rw [← Fintype.sum_equiv axes (fun j => ((a.val (axes j)).val : ℂ) * w (axes j)) _ (fun _ => rfl)]
  simp only [joinGibbsPrice, joinGibbsDigitChart, Function.Embedding.coeFn_mk, dite_eq_left hb,
    Sum.elim_inl, occupationPrice, w, Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inr,
    mul_zero, Finset.sum_const_zero, add_zero, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  exact Finset.sum_congr rfl fun j _ => by rw [hvalue, mul_comm]

set_option maxHeartbeats 1400000 in
private theorem joinFlagZeroGibbsPrice (V : Run Q r)
    {ι κ : Type} [Fintype ι] (axes : ι ⊕ κ ≃ JoinModes (Q := Q)) (price : ι → ℝ)
    (a : ↥(joinCountOverflowLabels V)) :
    joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => 0)
      ((joinNumberEquiv V).symm (Sum.inr a)) = 0 :=
  joinGibbsDigitChart_price_gt_cap V axes price _ _ (Finset.mem_filter.mp a.property).2

set_option maxHeartbeats 1400000 in
private theorem joinRotatedOrdinary_form (V : Run Q r)
    (U : Unitary (Register (JoinModes (Q := Q))) (Register (JoinModes (Q := Q))))
    {ι κ : Type} [Fintype ι] [Fintype κ] (axes : ι ⊕ κ ≃ JoinModes (Q := Q)) (price : ι → ℝ)
    (v : (Register (CutString (joinOnlyPart Q))).E) :
    let w (j : JoinModes (Q := Q)) := Sum.elim (fun i => (price i : ℂ)) (fun _ => 0) (axes.symm j)
    let z := joinOrdinaryColumn V U v
    ⟪v, joinRotatedGibbsDigits V U axes price (fun _ => 0) v⟫_ℂ =
      ∑ a : JoinCap V, (∑ j, ((a.val j).val : ℂ) * w j) * (z.ofLp a * conj (z.ofLp a)) := by
  intro w z
  rw [joinRotatedGibbsDigits_form]
  let e := joinNumberEquiv V
  let p (a : JoinLabels V) :=
    (joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => 0) a : ℂ) *
      (⟪joinSpectralBasis V U a, joinChargedColumn V v⟫_ℂ *
        conj ⟪joinSpectralBasis V U a, joinChargedColumn V v⟫_ℂ)
  change (∑ a, p a) = _
  rw [Fintype.sum_equiv e p (fun a => p (e.symm a)) (fun a => congrArg p (e.symm_apply_apply a).symm),
    Fintype.sum_sum_type]
  have hz : (∑ a : ↥(joinCountOverflowLabels V), p (e.symm (Sum.inr a))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    dsimp only [p, e]
    rw [joinFlagZeroGibbsPrice, Complex.ofReal_zero, zero_mul]
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [p, e]
  rw [joinOrdinaryGibbsPrice V axes price a]
  rfl

/-- The actual spectator array retains the full admitted body index, old
complementary digits and ordinary post-removal occupations. -/
abbrev JoinOldRemovalIndex (V : Run Q r) :=
  Fin (D d R Q.start) × CutString (joinOldSpectator Q) × CappedRemovalIndex (JoinModes (Q := Q)) V.oldReceipt.cap

/-- Physical join-mode coordinates of the removed leg in each actual section. -/
def joinOldRemovalColumn (V : Run Q r)
    (U : Unitary (Register (JoinModes (Q := Q))) (Register (JoinModes (Q := Q))))
    (v : Letters.E) (a : JoinOldRemovalIndex V) : (Register (JoinModes (Q := Q))).E :=
  U (cappedRemovalColumn V.oldReceipt.cap (joinOrdinaryColumn V U
    (oldJoinSection Q a.2.1 (admittedOldDigitVector V v a.1))) a.2.2)

set_option maxHeartbeats 1400000 in
/-- The ordinary price on the admitted physical memory equals the
one-body form on the actual removal array. The price is expressed on the
original join axes, and all auxiliary indices use counting measure. -/
theorem joinOldMemoryForm_eq_removal (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (π : Path Q.timing) (U : Unitary (Register (JoinModes (Q := Q))) (Register (JoinModes (Q := Q))))
    {ι κ : Type} [Fintype ι] [Fintype κ] (axes : ι ⊕ κ ≃ JoinModes (Q := Q)) (price : ι → ℝ)
    (T : Op (Register (JoinModes (Q := Q))))
    (hdiag : ∀ v j, ((isometry U.toLinearIsometry T) v).ofLp j =
      Sum.elim (fun i => (price i : ℂ)) (fun _ => 0) (axes.symm j) * v.ofLp j)
    (v : Letters.E) :
    joinOldMemoryForm V q (joinRotatedGibbsDigits V U axes price (fun _ => 0)) v =
      ∑ a : JoinOldRemovalIndex V, (⟪joinOldRemovalColumn V U v a, T (joinOldRemovalColumn V U v a)⟫_ℂ).re := by
  rw [joinOldMemoryForm_eq_sections V hq π]
  simp only [JoinOldRemovalIndex, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  let u := oldJoinSection Q a (admittedOldDigitVector V v j)
  let w (k : JoinModes (Q := Q)) := Sum.elim (fun i => (price i : ℂ)) (fun _ => 0) (axes.symm k)
  let z := joinOrdinaryColumn V U u
  have hform := joinRotatedOrdinary_form V U axes price u
  have hrem := rotatedRemoval_eq_diagonal (I := JoinModes (Q := Q)) V.oldReceipt.cap U T w hdiag z
  change (⟪u, joinRotatedGibbsDigits V U axes price (fun _ => 0) u⟫_ℂ).re =
    ∑ k : CappedRemovalIndex (JoinModes (Q := Q)) V.oldReceipt.cap,
      (⟪U (cappedRemovalColumn V.oldReceipt.cap z k), T (U (cappedRemovalColumn V.oldReceipt.cap z k))⟫_ℂ).re
  refine (congrArg Complex.re hform).trans ?_
  refine Eq.trans ?_ hrem
  exact congrArg Complex.re (sumFintype_eq _ _ _)

end QG.Scalar.Records
