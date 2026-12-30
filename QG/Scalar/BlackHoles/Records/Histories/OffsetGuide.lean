import QG.Scalar.BlackHoles.Records.Histories.OccupationPair
import QG.Scalar.BlackHoles.Records.Histories.GuideOrthogonal

/-! Construction of the offset guide in the actual tape register. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.BodyLaunch QG.Canonical.GuideOffset

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}

abbrev FreshString (D : Receiver t L P) := ∀ u : t.Port, ∀ m : Mode R, Fin (P.digits (D.fresh u m))

private theorem offset_fresh_preimage (D : Receiver t L P) {j : Fin P.n} (hj : j ∉ D.old) :
    ∃ q : t.Port × Mode R, D.fresh q.1 q.2 = j := by
  by_contra hn
  exact hj ((Set.ext_iff.mp D.split j).mpr hn)

private def joinTape (D : Receiver t L P) (a : OldString D) (b : FreshString D) : P.String :=
  fun j => if h : j ∈ D.old then a ⟨j,h⟩ else
    let q := Classical.choose (offset_fresh_preimage D h)
    have hq : D.fresh q.1 q.2 = j := Classical.choose_spec (offset_fresh_preimage D h)
    Fin.cast (congrArg P.digits hq) (b q.1 q.2)

/-- The old labels and all variable-cap fresh labels are a coordinate
presentation of the actual tape strings. -/
def guideTapeCoordinates (D : Receiver t L P) : P.String ≃ OldString D × FreshString D where
  toFun b := (oldPart D b, fun u m => b (D.fresh u m))
  invFun a := joinTape D a.1 a.2
  left_inv b := by
    funext j
    by_cases hj : j ∈ D.old
    · simp [joinTape, oldPart, hj]
    · apply Fin.ext
      simp only [joinTape, dite_eq_right hj, Fin.val_cast]
      let q := Classical.choose (offset_fresh_preimage D hj)
      have hq : D.fresh q.1 q.2 = j := Classical.choose_spec (offset_fresh_preimage D hj)
      exact congrArg (fun l => (b l).val) hq
  right_inv a := by
    apply Prod.ext
    · funext j
      simp [oldPart, joinTape, j.property]
    · funext u m
      apply Fin.ext
      have h := fresh_not_old D u m
      simp only [joinTape, dite_eq_right h, Fin.val_cast]
      let q := Classical.choose (offset_fresh_preimage D h)
      have hq : q = (u,m) := D.distinct (Classical.choose_spec (offset_fresh_preimage D h))
      change (a.2 q.1 q.2).val = _
      rw [hq]

private def freshCoefficient (D : Receiver t L P) (ρ : ℝ) (π : Path t) (b : FreshString D) : ℂ :=
  ∏ u : t.Port, occupationCoefficient (unitCoefficient D u ρ) (π u).val
    (fun m => (b u m).val)

private theorem freshCoefficient_self (D : Receiver t L P) (ρ : ℝ) (π : Path t)
    (h : ∀ u, 0 < weight D u ρ) :
    (∑ b : FreshString D, conj (freshCoefficient D ρ π b) * freshCoefficient D ρ π b) = 1 := by
  simp only [freshCoefficient, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (u : t.Port) (b : ∀ m : Mode R, Fin (P.digits (D.fresh u m))) =>
    conj (occupationCoefficient (unitCoefficient D u ρ) (π u).val (fun m => (b m).val)) *
      occupationCoefficient (unitCoefficient D u ρ) (π u).val (fun m => (b m).val))]
  apply Finset.prod_eq_one
  intro u _
  exact occupationCoefficient_unit_self D u ρ (h u) _ _ (fun m => (π u).isLt.trans_le (D.units u m))

private def offsetBasis (D : Receiver t L P) (ρ : ℝ) (π : Path t) (a : OldString D) : P.H.E :=
  WithLp.toLp 2 fun b : P.String =>
    if oldPart D b = a then pathCoefficient D ρ π b else 0

private theorem offsetBasis_coeff (D : Receiver t L P) (ρ : ℝ) (π : Path t)
    (a : OldString D) (b : P.String) :
    ⟪ket b,offsetBasis D ρ π a⟫_ℂ = if oldPart D b = a then pathCoefficient D ρ π b else 0 :=
  EuclideanSpace.basisFun_inner _ _ _ b

private theorem offsetBasis_orthonormal (D : Receiver t L P) (ρ : ℝ) (π : Path t)
    (h : ∀ u, 0 < weight D u ρ) : Orthonormal ℂ (offsetBasis D ρ π) := by
  rw [orthonormal_iff_ite]
  intro a a'
  rw [← (EuclideanSpace.basisFun P.String ℂ).sum_inner_mul_inner]
  have hterm (b : P.String) :
      ⟪offsetBasis D ρ π a,ket b⟫_ℂ * ⟪ket b,offsetBasis D ρ π a'⟫_ℂ =
        (conj (if oldPart D b = a then pathCoefficient D ρ π b else 0)) *
          (if oldPart D b = a' then pathCoefficient D ρ π b else 0) := by
    rw [← inner_conj_symm (offsetBasis D ρ π a) (ket b), offsetBasis_coeff, offsetBasis_coeff]
  change (∑ b : P.String, ⟪offsetBasis D ρ π a,ket b⟫_ℂ * ⟪ket b,offsetBasis D ρ π a'⟫_ℂ) = _
  simp_rw [hterm]
  let f (p : OldString D × FreshString D) :=
    (conj (if p.1 = a then freshCoefficient D ρ π p.2 else 0)) *
      (if p.1 = a' then freshCoefficient D ρ π p.2 else 0)
  change (∑ b : P.String, f (guideTapeCoordinates D b)) = _
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  have hs (o : OldString D) :
      (∑ b : FreshString D, f (o,b)) = if o = a ∧ o = a' then 1 else 0 := by
    simp only [f]
    by_cases ha : o = a
    · by_cases ha' : o = a'
      · simp only [ite_eq_left ha, ite_eq_left ha', ite_eq_left (And.intro ha ha'),
          freshCoefficient_self D ρ π h]
      · simp only [ite_eq_left ha, ite_eq_right ha', mul_zero, Finset.sum_const_zero,
          ite_eq_right (fun hp : o = a ∧ o = a' => ha' hp.2)]
    · simp only [ite_eq_right ha, map_zero, zero_mul, Finset.sum_const_zero,
        ite_eq_right (fun hp : o = a ∧ o = a' => ha hp.1)]
  simp_rw [hs]
  by_cases he : a = a'
  · subst a'
    simp
  · rw [ite_eq_right he]
    exact Finset.sum_eq_zero fun o _ => by
      have hn : ¬ (o = a ∧ o = a') := fun hp => he (hp.1.symm.trans hp.2)
      rw [ite_eq_right hn]

private def offsetEmbed (D : Receiver t L P) (ρ : ℝ) (π : Path t)
    (h : ∀ u, 0 < weight D u ρ) : Iso (OldRegister D) P.H := by
  let e := EuclideanSpace.basisFun (OldString D) ℂ
  let U := e.toBasis.constr ℂ (offsetBasis D ρ π)
  have hU : U ∘ (e.toBasis : OldString D → (OldRegister D).E) = offsetBasis D ρ π := by
    funext a
    exact e.toBasis.constr_basis ℂ _ a
  exact U.isometryOfOrthonormal (v := e.toBasis) e.orthonormal
    (hU.symm ▸ offsetBasis_orthonormal D ρ π h)

private theorem offsetEmbed_ket (D : Receiver t L P) (ρ : ℝ) (π : Path t)
    (h : ∀ u, 0 < weight D u ρ) (a : OldString D) :
    offsetEmbed D ρ π h (ket a) = offsetBasis D ρ π a := by
  let e := EuclideanSpace.basisFun (OldString D) ℂ
  change e.toBasis.constr ℂ _ (e.toBasis a) = _
  exact e.toBasis.constr_basis ℂ _ a

private theorem offsetEmbed_coeff (D : Receiver t L P) (ρ : ℝ) (π : Path t)
    (h : ∀ u, 0 < weight D u ρ) (v : (OldRegister D).E) (b : P.String) :
    ⟪ket b,offsetEmbed D ρ π h v⟫_ℂ = pathCoefficient D ρ π b * ⟪ket (oldPart D b),v⟫_ℂ := by
  have hrepr : (∑ a : OldString D, ⟪ket a,v⟫_ℂ • ket a) = v :=
    (EuclideanSpace.basisFun (OldString D) ℂ).sum_repr' _
  conv_lhs => rw [← hrepr]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single (oldPart D b)]
  · rw [offsetEmbed_ket, offsetBasis_coeff, ite_eq_left rfl, mul_comm]
  · intro a _ ha
    rw [offsetEmbed_ket, offsetBasis_coeff, ite_eq_right (Ne.symm ha), mul_zero]
  · simp

section Construction

variable {M : Hilbert} {ε : ℝ} (D : Receiver t L P) (oldInput : Iso M (OldRegister D))
variable (W : Window D ε)

/-- Insert the normalized fresh occupation coefficients on the offset
window. At zero and beyond the window use the original guide encoding. -/
def offsetGuide (ρ : ℝ) (π : Path t) : Iso M P.H :=
  if hρ : ρ ≠ 0 ∧ ρ ∈ Set.Icc (-width R) (width R) then
    (offsetEmbed D ρ π (fun u => (W ρ hρ.2 u).1)).comp oldInput
  else guideFromOld D oldInput π

theorem offsetGuide_zero : offsetGuide D oldInput W 0 = guideFromOld D oldInput := by
  funext π
  simp [offsetGuide]

theorem offsetGuide_outside {ρ : ℝ} (hρ : ρ ∉ Set.Icc (-width R) (width R)) :
    offsetGuide D oldInput W ρ = guideFromOld D oldInput := by
  funext π
  simp [offsetGuide, hρ]

private theorem guideFromOld_selected_sum (π : Path t) (v : M.E) (b : P.String) :
    (∑ a : P.String, if letter D π a ∧ identical P D.old a b then
      ⟪ket a, guideFromOld D oldInput π v⟫_ℂ else 0) = ⟪ket (oldPart D b),oldInput v⟫_ℂ := by
  have ha (a : P.String) :
      letter D π a ∧ identical P D.old a b ↔ a = guideString D π (oldPart D b) := by
    constructor
    · rintro ⟨hl, hi⟩
      have hOld : oldPart D a = oldPart D b := funext fun j => hi j.val j.property
      rw [← hOld, guideString_oldPart D hl]
    · rintro rfl
      refine ⟨guideString_letter D π _, ?_⟩
      intro j hj
      exact congrFun (oldPart_guideString D π (oldPart D b)) ⟨j,hj⟩
  simp_rw [ha]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), guideFromOld_coeff,
    ite_eq_left (guideString_letter D π _), oldPart_guideString]

/-- A nonzero offset in the window changes the fresh coefficient and
preserves the old coefficient at each addressed tape string. -/
theorem offsetGuide_coeff {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-width R) (width R)) (hz : ρ ≠ 0)
    (π : Path t) (v : M.E) (b : P.String) :
    ⟪ket b,offsetGuide D oldInput W ρ π v⟫_ℂ =
      pathCoefficient D ρ π b * ⟪ket (oldPart D b),oldInput v⟫_ℂ := by
  rw [offsetGuide, dite_eq_left ⟨hz,hρ⟩]
  exact offsetEmbed_coeff D ρ π (fun u => (W ρ hρ u).1) (oldInput v) b

/-- The constructed isometries satisfy the canonical offset-column law. -/
theorem offsetGuide_columns : Columns D M (guideFromOld D oldInput) (offsetGuide D oldInput W) := by
  refine ⟨offsetGuide_zero D oldInput W, ?_⟩
  intro ρ hρ hz π v b
  rw [guideFromOld_selected_sum D oldInput]
  exact offsetGuide_coeff D oldInput W hρ hz π v b

end Construction

end QG.Scalar.Records
