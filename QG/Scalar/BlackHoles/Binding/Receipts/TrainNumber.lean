import QG.Canonical.BlackHoles.TrainTransfer
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Number truncation on the full oscillator memory of the supplied reset.
The accepted string is recorded coherently. Outside the cap, the tape receives a
fixed overflow string and the environment retains the occupation label. -/

noncomputable section
open scoped Classical InnerProductSpace BigOperators
open QG.ScalarModel QG.ScalarModel.RecordTape QG.Witness QG.Recognition
open QG.Scalar.Records QG.Canonical.TrainTransfer

namespace QG.Scalar.Binding.TrainNumber

variable (P : Tape)

abbrev Occupation := Fin P.n → ℕ

def counts (s : P.String) : Occupation P := fun j => (s j).val

/-- The string consisting of the reserved top digit at every site. -/
def overflowString : P.String := fun j =>
  ⟨P.digits j - 1, by have := P.positive j; omega⟩

/-- The exact string for an accepted occupation and the reserved string otherwise. -/
def letter (a : Occupation P) : P.String :=
  if h : accepted P a then fun j => ⟨a j, by have := h j; omega⟩ else overflowString P

private def environmentLabel (a : Occupation P) : Occupation P :=
  if accepted P a then 0 else a

private theorem counts_letter (a : Occupation P) (h : accepted P a) :
    counts P (letter P a) = a := by
  rw [letter, dite_eq_left h]
  rfl

private theorem accepted_letter (a : Occupation P) :
    accepted P (counts P (letter P a)) ↔ accepted P a := by
  by_cases h : accepted P a
  · rw [counts_letter P a h]
  · have ⟨j, hj⟩ := not_forall.mp h
    rw [letter, dite_eq_right h]
    refine iff_of_false (fun ha => ?_) h
    have ha' := ha j
    change P.digits j - 1 + 1 < P.digits j at ha'
    have := P.positive j
    omega

private theorem letter_eq_of_accepted (a : Occupation P) (s : P.String)
    (hs : accepted P (counts P s)) : letter P a = s ↔ a = counts P s := by
  constructor
  · intro he
    have ha := (accepted_letter P a).mp (he ▸ hs)
    exact (counts_letter P a ha).symm.trans (congrArg (counts P) he)
  · rintro rfl
    ext j
    exact congrFun (counts_letter P (counts P s) hs) j

private theorem overflow_action (s : P.String) :
    overflow P (ket s) = if accepted P (counts P s) then 0 else ket s := by
  have he : (∃ j, (s j).val + 1 = P.digits j) ↔ ¬ accepted P (counts P s) := by
    constructor
    · rintro ⟨j, hj⟩ h
      exact (Nat.ne_of_lt (h j)) hj
    · intro h
      obtain ⟨j, hj⟩ := not_forall.mp h
      exact ⟨j, by have := (s j).isLt; change ¬(s j).val + 1 < P.digits j at hj; omega⟩
  rw [overflow, sum_apply, Finset.sum_eq_single s]
  · by_cases h : accepted P (counts P s)
    · rw [ite_eq_right (mt he.mp (not_not_intro h)), ite_eq_left h, zero_apply]
    · rw [ite_eq_left (he.mpr h), ite_eq_right h, diag, mu_ket, ite_eq_left rfl]
  · intro u _ hu
    by_cases h : ∃ j, (u j).val + 1 = P.digits j
    · rw [ite_eq_left h, diag, mu_ket, ite_eq_right hu]
    · rw [ite_eq_right h, zero_apply]
  · simp

variable {H : Hilbert} (basis : Occupation P → H.E)
  (unit : ∀ a b, ⟪basis a, basis b⟫_ℂ = if a = b then 1 else 0)
  (total : Dense (Submodule.span ℂ (Set.range basis) : Set H.E))

include unit total in
private theorem readTape_exists :
    ∃ D : Channel H P.H, ∀ (T : Op P.H) a b,
      ⟪basis a, D.pull T (basis b)⟫_ℂ =
        ⟪ket (letter P a), T (ket (letter P b))⟫_ℂ *
          ⟪basis (environmentLabel P a), basis (environmentLabel P b)⟫_ℂ := by
  obtain ⟨L, ⟨J⟩⟩ := hasSplit P.H H
  let v (a : Occupation P) := J.pair (ket (letter P a)) (basis (environmentLabel P a))
  have hgram : Matrix.gram ℂ v = Matrix.gram ℂ basis := by
    ext a b
    rw [Matrix.gram_apply, Matrix.gram_apply]
    change ⟪J.pair (ket (letter P a)) (basis (environmentLabel P a)),
      J.pair (ket (letter P b)) (basis (environmentLabel P b))⟫_ℂ = ⟪basis a, basis b⟫_ℂ
    rw [J.inner, ket_inner, unit (environmentLabel P a) (environmentLabel P b), unit a b]
    by_cases ha : accepted P a <;> by_cases hb : accepted P b
    · have hab : letter P a = letter P b ↔ a = b := by
        rw [letter_eq_of_accepted P a (letter P b) ((accepted_letter P b).mpr hb),
          counts_letter P b hb]
      simp [environmentLabel, ha, hb, hab]
    · have hab : letter P a ≠ letter P b := by
        intro h
        exact hb ((accepted_letter P b).mp (h ▸ (accepted_letter P a).mpr ha))
      have hne : a ≠ b := fun e => hb (e ▸ ha)
      simp [hab, hne]
    · have hab : letter P a ≠ letter P b := by
        intro h
        exact ha ((accepted_letter P a).mp (h.symm ▸ (accepted_letter P b).mpr hb))
      have hne : a ≠ b := fun e => ha (e.symm ▸ hb)
      simp [hab, hne]
    · simp [letter, environmentLabel, ha, hb]
  have htotal := (totalSpan basis).mpr total
  have hnorm := QG.Registration.combination_norm hgram
  let V := (Finsupp.linearCombination ℂ v).extendOfIsometry htotal hnorm
  have hv (a : Occupation P) : V (basis a) = v a := by
    have he := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ v) htotal hnorm
      (Finsupp.single a 1)
    simpa only [Finsupp.linearCombination_single, one_smul] using he
  refine ⟨process J.left V, fun T a b => ?_⟩
  change ⟪basis a, sandwich V.toContinuousLinearMap (J.left.pull T) (basis b)⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪V (basis a), J.left.pull T (V (basis b))⟫_ℂ = _
  rw [hv, hv]
  exact (congrArg (fun z => ⟪v a, z⟫_ℂ) (J.first T _ _)).trans (J.inner _ _ _ _)

/-- The tape channel on the full supplied number basis. -/
def readTape : Channel H P.H :=
  (readTape_exists P basis unit total).choose

private theorem matrix_entry (T : Op P.H) (a b : Occupation P) :
    ⟪basis a, (readTape P basis unit total).pull T (basis b)⟫_ℂ =
      ⟪ket (letter P a), T (ket (letter P b))⟫_ℂ *
        ⟪basis (environmentLabel P a), basis (environmentLabel P b)⟫_ℂ :=
  (readTape_exists P basis unit total).choose_spec T a b

/-- The accepted matrix units are the full memory rank-one operators. -/
theorem numbers (s t : P.String) (hs : accepted P (counts P s))
    (ht : accepted P (counts P t)) :
    (readTape P basis unit total).pull (mu s t) = outer (basis (counts P s)) (basis (counts P t)) := by
  have htotal := (totalSpan basis).mpr total
  apply onTotal htotal
  intro b
  apply eqByTotal htotal
  intro a
  rw [matrix_entry, ketEntry, outer, InnerProductSpace.rankOne_apply, inner_smul_right,
    unit (counts P t) b, unit a (counts P s)]
  simp only [letter_eq_of_accepted P a s hs, letter_eq_of_accepted P b t ht]
  by_cases ha : a = counts P s <;> by_cases hb : b = counts P t
  · subst a b
    simp only [environmentLabel, hs, ht, ite_true, and_self, mul_one, unit 0 0]
  · have hne := Ne.symm hb
    simp [ha, hb, hne]
  · simp [ha, hb]
  · have hne := Ne.symm hb
    simp [ha, hb, hne]

/-- The overflow effect vanishes on every accepted vector and fixes every rejected one. -/
theorem flags (a : Occupation P) :
    (readTape P basis unit total).pull (overflow P) (basis a) =
      if accepted P a then 0 else basis a := by
  apply eqByTotal ((totalSpan basis).mpr total)
  intro b
  rw [matrix_entry, overflow_action]
  simp only [accepted_letter]
  by_cases h : accepted P a
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h]
    have hh := matrix_entry P basis unit total (1 : Op P.H) b a
    rw [(readTape P basis unit total).total, one_apply_eq_self, one_apply_eq_self] at hh
    exact hh.symm

/-- The pulled-back tape flag is the orthogonal projection onto the rejected occupations. -/
theorem overflow_projection :
    IsStarProjection ((readTape P basis unit total).pull (overflow P)) := by
  have htotal := (totalSpan basis).mpr total
  let Q := (readTape P basis unit total).pull (overflow P)
  have hQ (a : Occupation P) : Q (basis a) = if accepted P a then 0 else basis a :=
    flags P basis unit total a
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · change Q * Q = Q
    apply onTotal htotal
    intro a
    rw [mul_apply_eq_comp]
    by_cases ha : accepted P a
    · rw [hQ, ite_eq_left ha, map_zero]
    · simp only [hQ, ite_eq_right ha]
  · change Q.adjoint = Q
    apply onTotal htotal
    intro b
    apply eqByTotal htotal
    intro a
    rw [ContinuousLinearMap.adjoint_inner_right, hQ a, hQ b]
    by_cases he : a = b
    · subst b
      by_cases ha : accepted P a <;> simp [ha]
    · by_cases ha : accepted P a <;> by_cases hb : accepted P b <;> simp [ha, hb, unit a b, he]

/-- On any rejected number vector the tape is in the chosen overflow state. -/
theorem rejected_read (a : Occupation P) (h : ¬ accepted P a) (T : Op P.H) :
    ⟪basis a, (readTape P basis unit total).pull T (basis a)⟫_ℂ =
      (stateAt (overflowString P)).read T := by
  rw [matrix_entry, letter, dite_eq_right h, unit (environmentLabel P a) (environmentLabel P a),
    ite_eq_left rfl, mul_one]
  exact (pureRead _ ((EuclideanSpace.basisFun P.String ℂ).norm_eq_one (overflowString P)) _).symm

/-- The channel and its two exact fields for a supplied physical reset. -/
theorem reset_read {c : Constants} {x : Realized c} {packet : Fin P.n → Amp}
    (reset : Reset x packet) :
    ∃ D : Channel reset.memory P.H,
      (∀ s t : P.String, accepted P (counts P s) → accepted P (counts P t) →
        D.pull (mu s t) = outer (reset.basis (counts P s)) (reset.basis (counts P t))) ∧
      (∀ a, D.pull (overflow P) (reset.basis a) = if accepted P a then 0 else reset.basis a) :=
  ⟨readTape P reset.basis reset.unit reset.total,
    numbers P reset.basis reset.unit reset.total, flags P reset.basis reset.unit reset.total⟩

end QG.Scalar.Binding.TrainNumber
