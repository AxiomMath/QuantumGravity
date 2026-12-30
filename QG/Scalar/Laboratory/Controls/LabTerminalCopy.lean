import QG.Scalar.Laboratory.Controls.LabFreshCalibration
import QG.Scalar.Laboratory.Controls.LabGateInvolution

/-! Exact first and copied second records on the original occupation
rows of the ordinary comparison, including the vacant input. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private tokenAt_not_ready tokenAt_unique from QG.Canonical.Propagation

variable {ι : Type}

private theorem labWriterValue_unique {W : Writers ι} {a : ι → ℕ} {last : Bool}
    {l k : ScalarModel.Lab.Letter} (hl : writerValue W a last l) (hk : writerValue W a last k) : l = k :=
  Prod.ext (tokenAt_unique (hl false) (hk false)) (tokenAt_unique (hl true) (hk true))

private theorem labRecordAt_ready {W : Writers ι} {a : ι → ℕ} {last : Bool}
    (h : ∀ b, ready (W last b) a) : recordAt W last a = some none := by
  rw [recordAt, ite_eq_left h]

private theorem labRecordAt_word {W : Writers ι} {a : ι → ℕ} {last : Bool}
    {l : ScalarModel.Lab.Letter} (h : writerValue W a last l) : recordAt W last a = some (some l) := by
  have hReady : ¬∀ b, ready (W last b) a := fun h' => tokenAt_not_ready (h false) (h' false)
  have hExists : ∃ k, writerValue W a last k := ⟨l, h⟩
  rw [recordAt, ite_eq_right hReady, dite_eq_left hExists, labWriterValue_unique hExists.choose_spec h]

/-- The terminal law for a ready input and for the first and second
read of a concrete written letter. -/
theorem labRecordRead_ready {W : Writers ι} {a : ι → ℕ} (h : ∀ t b, ready (W t b) a) :
    readPair W a = some (none, none) ∧ writerRead W a = some (none, none) := by
  constructor
  · unfold readPair
    rw [labRecordAt_ready (h false), labRecordAt_ready (h true)]
    rfl
  · exact ite_eq_left (fun t b i => h t b i)

theorem labRecordRead_first {W : Writers ι} {a : ι → ℕ} {l : ScalarModel.Lab.Letter}
    (hFirst : writerValue W a false l) (hLast : ∀ b, ready (W true b) a) :
    readPair W a = recorded .first l ∧ writerRead W a = recorded .first l := by
  constructor
  · unfold readPair
    rw [labRecordAt_word hFirst, labRecordAt_ready hLast]
    rfl
  · have hReady : ¬∀ t b i, a (W t b i) = 0 := fun h => tokenAt_not_ready (hFirst false) (h false false)
    have hExists : ∃ k, writerValue W a false k := ⟨l, hFirst⟩
    have hz : ∀ b i, a (W true b i) = 0 := fun b i => hLast b i
    rw [writerRead, ite_eq_right hReady, dite_eq_left hExists, ite_eq_left hz,
      labWriterValue_unique hExists.choose_spec hFirst]
    rfl

theorem labRecordRead_second {W : Writers ι} {a : ι → ℕ} {l : ScalarModel.Lab.Letter}
    (hFirst : writerValue W a false l) (hLast : writerValue W a true l) :
    readPair W a = recorded .second l ∧ writerRead W a = recorded .second l := by
  constructor
  · unfold readPair
    rw [labRecordAt_word hFirst, labRecordAt_word hLast]
    rfl
  · have hReady : ¬∀ t b i, a (W t b i) = 0 := fun h => tokenAt_not_ready (hFirst false) (h false false)
    have hReady' : ¬∀ b i, a (W true b i) = 0 := fun h => tokenAt_not_ready (hLast false) (h false)
    have hExists : ∃ k, writerValue W a false k := ⟨l, hFirst⟩
    have hExists' : ∃ k, writerValue W a true k := ⟨l, hLast⟩
    rw [writerRead, ite_eq_right hReady, dite_eq_left hExists, ite_eq_right hReady', dite_eq_left hExists',
      labWriterValue_unique hExists.choose_spec hFirst, labWriterValue_unique hExists'.choose_spec hLast]
    rfl

private theorem labWriter_address_ne (W : Writers ι)
    (hW : Function.Injective (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2))
    {t b t' b' : Bool} (h : t ≠ t' ∨ b ≠ b') (i j : Fin 4) : W t b i ≠ W t' b' j := by
  intro e
  have he := hW (a₁ := (t, b, i)) (a₂ := (t', b', j)) e
  exact h.elim (fun ht => ht (congrArg Prod.fst he)) (fun hb => hb (congrArg (Prod.fst ∘ Prod.snd) he))

/-- A genuine second use copies the exact letter and keeps the first
record. Both reads describe the same propagated occupation. -/
theorem labRecordCopy_second (W : Writers ι)
    (hW : Function.Injective (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2))
    {a : ι → ℕ} {l : ScalarModel.Lab.Letter} (hFirst : writerValue W a false l)
    (hLast : ∀ b, ready (W true b) a) :
    let d := propagate (W false true) (W true true) (propagate (W false false) (W true false) a)
    readPair W d = recorded .second l ∧ writerRead W d = recorded .second l := by
  let u := propagate (W false false) (W true false) a
  let d := propagate (W false true) (W true true) u
  have hU {t b : Bool} (h : t ≠ true ∨ b ≠ false) (i : Fin 4) : u (W t b i) = a (W t b i) :=
    propagate_spectator _ (fun ⟨j, hj⟩ => labWriter_address_ne W hW h i j hj.symm)
  have hD {t b : Bool} (h : t ≠ true ∨ b ≠ true) (i : Fin 4) : d (W t b i) = u (W t b i) :=
    propagate_spectator _ (fun ⟨j, hj⟩ => labWriter_address_ne W hW h i j hj.symm)
  have hInj (b : Bool) : Function.Injective (W true b) := fun i j hij =>
    congrArg (Prod.snd ∘ Prod.snd) (hW (a₁ := (true, b, i)) (a₂ := (true, b, j)) hij)
  have hFirst' (b : Bool) : tokenAt (W false b) u (if b then l.2 else l.1) :=
    fun i => (hU (.inl (by decide)) i).trans (hFirst b i)
  have hReady' : ready (W true true) u := fun i => (hU (.inr (by decide)) i).trans (hLast true i)
  have hCopy₀ : tokenAt (W true false) u l.1 :=
    propagate_into_ready (hInj false) (hLast false) (token_of_tokenAt (hFirst false))
  have hCopy₁ : tokenAt (W true true) d l.2 :=
    propagate_into_ready (hInj true) hReady' (token_of_tokenAt (hFirst' true))
  apply labRecordRead_second (W := W) (a := d)
  · intro b i
    exact (hD (.inl (by decide)) i).trans (hFirst' b i)
  · intro b i
    cases b
    · exact (hD (.inr (by decide)) i).trans (hCopy₀ i)
    · exact hCopy₁ i

/-- The very same copy leaves both ready record rows and every other
occupation fixed on the vacant branch. -/
theorem labRecordCopy_ready (W : Writers ι) {a : ι → ℕ} (h : ∀ b, ready (W false b) a) :
    propagate (W false true) (W true true) (propagate (W false false) (W true false) a) = a := by
  rw [propagate_of_ready (h false), propagate_of_ready (h true)]

end QG.Scalar.Laboratory
