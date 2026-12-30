import QG.Canonical.BlackHoles.Driven

/-! Distinct paths have orthogonal guide columns, and the old input
embeds in the guide register at any one prescribed path. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.BodyLaunch

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}

theorem letters_eq (D : Receiver t L P) {π τ : Path t} {b : P.String}
    (hπ : letter D π b) (hτ : letter D τ b) : π = τ := by
  funext u
  apply Fin.ext
  exact (by simpa using (hπ u 0).symm.trans (hτ u 0))

theorem guideOffset_coefficient_support (D : Receiver t L P)
    {ρ : ℝ} {π : Path t} {b : P.String}
    (h : QG.Canonical.GuideOffset.pathCoefficient D ρ π b ≠ 0) :
    ∀ u : t.Port, ScalarModel.BH.Driven.units D b u = (π u).val := by
  intro u
  by_contra hu
  apply h
  unfold QG.Canonical.GuideOffset.pathCoefficient
  apply Finset.prod_eq_zero (Finset.mem_univ u)
  unfold QG.Canonical.GuideOffset.occupationCoefficient
  exact ite_eq_right hu

theorem inner_eq_zero_of_ket_support {v w : P.H.E}
    (h : ∀ b : P.String, ⟪ket b,v⟫_ℂ = 0 ∨ ⟪ket b,w⟫_ℂ = 0) :
    ⟪v,w⟫_ℂ = 0 := by
  rw [← (EuclideanSpace.basisFun P.String ℂ).sum_inner_mul_inner v w]
  apply Finset.sum_eq_zero
  intro b _
  change ⟪v,ket b⟫_ℂ * ⟪ket b,w⟫_ℂ = 0
  rcases h b with hb | hb
  · rw [← inner_conj_symm v (ket b), hb, map_zero, zero_mul]
  · rw [hb, mul_zero]

section Comparison

open QG.Canonical

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ} {f : Factors x}
variable {B : QG.Canonical.BH.System w f J F} {i : Bool} {A : QG.Canonical.BH.Occupation B}
variable {h : R ≥ A.first} {ε δ : ℝ}
variable {a : QG.Canonical.BH.Driven.Load A i h d s₀ ε δ}
variable {D : Receiver t L P} {z : Draw t}
variable (I : QG.Canonical.BH.Driven.GuideComparison a D z)

/-- Different exact fresh-digit strings are orthogonal. -/
theorem guide_inner (π τ : Path t) (v w : (Dits a.old).E) :
    ⟪I.guide π v,I.guide τ w⟫_ℂ = if π = τ then ⟪v,w⟫_ℂ else 0 := by
  by_cases hπτ : π = τ
  · subst τ
    simp
  · rw [ite_eq_right hπτ]
    apply inner_eq_zero_of_ket_support
    intro b
    by_cases hb : letter D π b
    · exact Or.inr (I.counts τ w b (fun ht => hπτ (letters_eq D hb ht)))
    · exact Or.inl (I.counts π v b hb)

/-- The offset changes the distribution within each port, while preserving
its total count on the window where the comparator specifies its columns. -/
theorem offsetGuide_inner {ρ : ℝ}
    (hρ : ρ = 0 ∨ ρ ∈ Set.Icc (-width R) (width R))
    (π τ : Path t) (v w : (Dits a.old).E) :
    ⟪I.offsetGuide ρ π v,I.offsetGuide ρ τ w⟫_ℂ = if π = τ then ⟪v,w⟫_ℂ else 0 := by
  by_cases hz : ρ = 0
  · subst ρ
    rw [I.offsetColumns.1]
    exact guide_inner I π τ v w
  by_cases hπτ : π = τ
  · subst τ
    simp
  · rw [ite_eq_right hπτ]
    apply inner_eq_zero_of_ket_support
    intro b
    rw [I.offsetColumns.2 ρ (hρ.resolve_left hz) hz π v b,
      I.offsetColumns.2 ρ (hρ.resolve_left hz) hz τ w b]
    by_cases hp : QG.Canonical.GuideOffset.pathCoefficient D ρ π b = 0
    · exact Or.inl (by rw [hp, zero_mul])
    · right
      have ht : QG.Canonical.GuideOffset.pathCoefficient D ρ τ b = 0 := by
        by_contra ht
        apply hπτ
        funext u
        exact Fin.ext ((guideOffset_coefficient_support D hp u).symm.trans
          (guideOffset_coefficient_support D ht u))
      rw [ht, zero_mul]

end Comparison

private theorem fresh_preimage (D : Receiver t L P) {j : Fin P.n} (hj : j ∉ D.old) :
    ∃ q : t.Port × QG.Canonical.GuideOffset.Mode R, D.fresh q.1 q.2 = j := by
  by_contra hn
  exact hj ((Set.ext_iff.mp D.split j).mpr hn)

theorem fresh_not_old (D : Receiver t L P) (u : t.Port)
    (m : QG.Canonical.GuideOffset.Mode R) : D.fresh u m ∉ D.old :=
  fun h => ((Set.ext_iff.mp D.split _).mp h) ⟨(u,m), rfl⟩

def guideString (D : Receiver t L P) (π : Path t) (a : OldString D) : P.String :=
  fun j => if h : j ∈ D.old then a ⟨j,h⟩ else
    let q := Classical.choose (fresh_preimage D h)
    have hq : D.fresh q.1 q.2 = j := Classical.choose_spec (fresh_preimage D h)
    ⟨if q.2.val = 0 then (π q.1).val else 0, by
      rw [← hq]
      split
      · exact (π q.1).isLt.trans_le (D.units q.1 q.2)
      · exact P.positive _⟩

theorem oldPart_guideString (D : Receiver t L P) (π : Path t) (a : OldString D) :
    oldPart D (guideString D π a) = a := by
  funext j
  simp [oldPart, guideString, j.property]

theorem guideString_letter (D : Receiver t L P) (π : Path t) (a : OldString D) :
    letter D π (guideString D π a) := by
  intro u m
  have h := fresh_not_old D u m
  simp only [guideString, dite_eq_right h, Fin.val_mk]
  let q := Classical.choose (fresh_preimage D h)
  have hq : q = (u,m) := D.distinct (Classical.choose_spec (fresh_preimage D h))
  change (if q.2.val = 0 then (π q.1).val else 0) = _
  rw [hq]

theorem guideString_oldPart (D : Receiver t L P) {π : Path t} {b : P.String}
    (hb : letter D π b) : guideString D π (oldPart D b) = b := by
  funext j
  by_cases hj : j ∈ D.old
  · simp [guideString, hj, oldPart]
  · apply Fin.ext
    simp only [guideString, dite_eq_right hj, Fin.val_mk]
    let q := Classical.choose (fresh_preimage D hj)
    have hq : D.fresh q.1 q.2 = j := Classical.choose_spec (fresh_preimage D hj)
    change (if q.2.val = 0 then (π q.1).val else 0) = _
    exact (hb q.1 q.2).symm.trans (congrArg (fun l => (b l).val) hq)

def guideEmbed (D : Receiver t L P) (π : Path t) : Iso (OldRegister D) P.H := by
  let e := EuclideanSpace.basisFun (OldString D) ℂ
  let U := e.toBasis.constr ℂ (fun a => ket (guideString D π a))
  have hU : U ∘ (e.toBasis : OldString D → (OldRegister D).E) =
      fun a => ket (guideString D π a) := by
    funext a
    exact e.toBasis.constr_basis ℂ _ a
  have horth := (EuclideanSpace.basisFun P.String ℂ).orthonormal.comp (guideString D π)
    (Function.LeftInverse.injective (oldPart_guideString D π))
  exact U.isometryOfOrthonormal (v := e.toBasis) e.orthonormal (hU.symm ▸ horth)

theorem guideEmbed_ket (D : Receiver t L P) (π : Path t) (a : OldString D) :
    guideEmbed D π (ket a) = ket (guideString D π a) := by
  let e := EuclideanSpace.basisFun (OldString D) ℂ
  change e.toBasis.constr ℂ (fun a => ket (guideString D π a)) (e.toBasis a) = _
  exact e.toBasis.constr_basis ℂ _ a

/-- Embed an arbitrary isometric old input into the register with the
prescribed fresh digits of the path. -/
def guideFromOld {M : Hilbert} (D : Receiver t L P) (oldInput : Iso M (OldRegister D))
    (π : Path t) : Iso M P.H :=
  (guideEmbed D π).comp oldInput

theorem guideFromOld_coeff {M : Hilbert} (D : Receiver t L P)
    (oldInput : Iso M (OldRegister D)) (π : Path t) (v : M.E) (b : P.String) :
    ⟪ket b,guideFromOld D oldInput π v⟫_ℂ =
      if letter D π b then ⟪ket (oldPart D b),oldInput v⟫_ℂ else 0 := by
  change ⟪ket b,guideEmbed D π (oldInput v)⟫_ℂ = _
  have hrepr : (∑ a : OldString D, ⟪ket a, oldInput v⟫_ℂ • ket a) = oldInput v :=
    (EuclideanSpace.basisFun (OldString D) ℂ).sum_repr' _
  conv_lhs => rw [← hrepr]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  have hket (a : OldString D) : ⟪ket b,guideEmbed D π (ket a)⟫_ℂ =
      if b = guideString D π a then 1 else 0 := by
    rw [guideEmbed_ket]
    exact (EuclideanSpace.basisFun P.String ℂ).inner_eq_ite _ _
  by_cases hb : letter D π b
  · rw [ite_eq_left hb, Finset.sum_eq_single (oldPart D b)]
    · rw [hket, guideString_oldPart D hb, ite_eq_left rfl, mul_one]
    · intro a' _ ha'
      have hba : b ≠ guideString D π a' := by
        intro h
        apply ha'
        rw [h, oldPart_guideString]
      rw [hket, ite_eq_right hba, mul_zero]
    · simp
  · rw [ite_eq_right hb]
    apply Finset.sum_eq_zero
    intro a' _
    have hba : b ≠ guideString D π a' :=
      fun h => hb (h ▸ guideString_letter D π a')
    rw [hket, ite_eq_right hba, mul_zero]

section Comparison

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ} {f : Factors x}
variable {B : QG.Canonical.BH.System w f J F} {i : Bool} {A : QG.Canonical.BH.Occupation B}
variable {h : R ≥ A.first} {ε δ : ℝ}
variable {a : QG.Canonical.BH.Driven.Load A i h d s₀ ε δ}
variable {D : Receiver t L P} {z : Draw t}

/-- The displayed old coefficients determine the guide isometry uniquely. -/
theorem guide_eq_guideFromOld (I : QG.Canonical.BH.Driven.GuideComparison a D z)
    (π : Path t) : I.guide π = guideFromOld D I.oldInput π := by
  ext v b
  have h := (I.oldCoefficients π v b).trans (guideFromOld_coeff D I.oldInput π v b).symm
  simpa only [ket, EuclideanSpace.basisFun_inner] using h

end Comparison

end QG.Scalar.Records
