import QG.Scalar.Laboratory.Controls.LabDecoder
import QG.Scalar.Laboratory.Controls.LabOccupationGate

/-! Decoder rotations on the complete ordinary occupation columns. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace
namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab QG.Recognition

variable {ι : Type} (I : OnePair ι)

def occupationLetter (a : ι → ℕ) (h : code I a) : Fin 4 :=
  ⟨a (I false) + 2 * a (I true), by obtain ⟨_, _⟩ := h; omega⟩

variable {I}

lemma setLetter_read (hI : Function.Injective I) (a : ι → ℕ) (r : Fin 4) (j : Bool) :
    setLetter I a r (I j) = digit r j := by
  have hn : I true ≠ I false := fun h => Bool.false_ne_true (hI h.symm)
  cases j <;> simp [setLetter, hn]

lemma setLetter_code (hI : Function.Injective I) (a : ι → ℕ) (r : Fin 4) :
    code I (setLetter I a r) := by
  have hr := r.isLt
  simp only [code, setLetter_read hI, digit, Bool.false_eq_true, ↓reduceIte]
  omega

lemma occupationLetter_set (hI : Function.Injective I) (a : ι → ℕ) (r : Fin 4) :
    occupationLetter I (setLetter I a r) (setLetter_code hI a r) = r := by
  apply Fin.ext
  simp only [occupationLetter, setLetter_read hI, digit, Bool.false_eq_true, ↓reduceIte]
  omega

lemma setLetter_occupation (hI : Function.Injective I) {a : ι → ℕ} (h : code I a) :
    setLetter I a (occupationLetter I a h) = a := by
  have hf := h.1
  have ht := h.2
  funext j
  by_cases h₀ : j = I false
  · subst j
    simp only [setLetter_read hI, digit, Bool.false_eq_true, ↓reduceIte, occupationLetter]
    omega
  by_cases h₁ : j = I true
  · subst j
    simp only [setLetter_read hI, digit, ↓reduceIte, occupationLetter]
    omega
  simp only [setLetter, h₀, h₁, ↓reduceIte]

lemma setLetter_overwrite (a : ι → ℕ) (r s : Fin 4) :
    setLetter I (setLetter I a r) s = setLetter I a s := by
  funext j
  by_cases h₀ : j = I false <;> by_cases h₁ : j = I true <;>
    simp only [setLetter, h₀, h₁, ↓reduceIte]

private lemma setLetter_eq (hI : Function.Injective I) {a d : ι → ℕ} {r s : Fin 4} :
    setLetter I a r = setLetter I d s ↔ r = s ∧ setLetter I a 0 = setLetter I d 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have e : digit r false + 2 * digit r true = digit s false + 2 * digit s true := by
        rw [← setLetter_read hI a r false, ← setLetter_read hI a r true,
          ← setLetter_read hI d s false, ← setLetter_read hI d s true, h]
      apply Fin.ext
      simp only [digit, Bool.false_eq_true, ↓reduceIte] at e
      omega
    · have e := congrArg (fun x => setLetter I x 0) h
      simpa only [setLetter_overwrite] using e
  · rintro ⟨rfl, h⟩
    have e := congrArg (fun x => setLetter I x r) h
    simpa only [setLetter_overwrite] using e

variable {H : Hilbert} (D : Columns H (ι → ℕ)) (b : Fin 3) (I)

def labDecoderColumn {H : Hilbert} (D : Columns H (ι → ℕ)) (b : Fin 3)
    (I : OnePair ι) (a : ι → ℕ) (v : D.rem.E) : H.E :=
  if h : code I a then
    ∑ r, decoderVector b (occupationLetter I a h) r • D.V (setLetter I a r) v
  else D.V a v

variable {I}

private theorem labColumn_inner (a d : ι → ℕ) (v u : D.rem.E) :
    ⟪D.V a v, D.V d u⟫_ℂ = if a = d then ⟪v, u⟫_ℂ else 0 := by
  by_cases h : a = d
  · subst d
    rw [ite_eq_left (show a = a from rfl), (D.V a).inner_map_map]
  · rw [ite_eq_right h, D.orthogonal a d h]

private theorem decoder_gram (hI : Function.Injective I) (a d : ι → ℕ) (v u : D.rem.E) :
    ⟪labDecoderColumn D b I a v, labDecoderColumn D b I d u⟫_ℂ = ⟪D.V a v, D.V d u⟫_ℂ := by
  by_cases ha : code I a <;> by_cases hd : code I d
  · rw [labDecoderColumn, dite_eq_left ha, labDecoderColumn, dite_eq_left hd]
    have hInner (r s : Fin 4) :
        ⟪D.V (setLetter I a r) v, D.V (setLetter I d s) u⟫_ℂ =
          if r = s ∧ setLetter I a 0 = setLetter I d 0 then ⟪v, u⟫_ℂ else 0 := by
      rw [labColumn_inner, setLetter_eq hI]
      split_ifs <;> rfl
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hInner]
    by_cases h : setLetter I a 0 = setLetter I d 0
    · simp only [h, and_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, ← mul_assoc, ← Finset.sum_mul]
      have hg : (∑ r, decoderVector b (occupationLetter I d hd) r *
          conj (decoderVector b (occupationLetter I a ha) r)) =
          if occupationLetter I a ha = occupationLetter I d hd then 1 else 0 := by
        simpa only [mul_comm] using
          labDecoder_orthonormal b (occupationLetter I a ha) (occupationLetter I d hd)
      have he : occupationLetter I a ha = occupationLetter I d hd ↔ a = d := by
        constructor
        · intro e
          rw [← setLetter_occupation hI ha, ← setLetter_occupation hI hd]
          exact (setLetter_eq hI).mpr ⟨e, h⟩
        · rintro rfl
          rfl
      rw [hg, labColumn_inner]
      simp only [he]
      split_ifs <;> simp
    · have hne : a ≠ d := fun e => h (congrArg (fun x => setLetter I x 0) e)
      simp [h, labColumn_inner, hne]
  · have hne : a ≠ d := fun e => hd (e ▸ ha)
    have hne' (r : Fin 4) : setLetter I a r ≠ d :=
      fun e => hd (e ▸ setLetter_code hI a r)
    rw [labDecoderColumn, dite_eq_left ha, labDecoderColumn, dite_eq_right hd, labColumn_inner,
      ite_eq_right hne]
    simp [labColumn_inner, hne']
  · have hne : a ≠ d := fun e => ha (e.symm ▸ hd)
    have hne' (r : Fin 4) : a ≠ setLetter I d r :=
      fun e => ha (e.symm ▸ setLetter_code hI d r)
    rw [labDecoderColumn, dite_eq_right ha, labDecoderColumn, dite_eq_left hd, labColumn_inner,
      ite_eq_right hne]
    simp [labColumn_inner, hne']
  · rw [labDecoderColumn, dite_eq_right ha, labDecoderColumn, dite_eq_right hd]

private theorem decoder_inverse (hI : Function.Injective I) {a : ι → ℕ} (ha : code I a) (v : D.rem.E) :
    (∑ k, conj (decoderVector b k (occupationLetter I a ha)) •
      labDecoderColumn D b I (setLetter I a k) v) = D.V a v := by
  have h (k : Fin 4) : labDecoderColumn D b I (setLetter I a k) v =
      ∑ r, decoderVector b k r • D.V (setLetter I a r) v := by
    rw [labDecoderColumn, dite_eq_left (setLetter_code hI a k)]
    simp only [occupationLetter_set hI, setLetter_overwrite]
  simp only [h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, labDecoder_complete, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), setLetter_occupation hI ha]

/-- The printed decoder acts unitarily on the original complete column
family and fixes occupations outside the two-rail code. -/
theorem labDecoder_unitary (hI : Function.Injective I) :
    ∃ U : Unitary H H, ∀ a v, U (D.V a v) = labDecoderColumn D b I a v := by
  let a := fun q : (ι → ℕ) × D.rem.E => D.V q.1 q.2
  let d := fun q : (ι → ℕ) × D.rem.E => labDecoderColumn D b I q.1 q.2
  have hd : Total d := by
    rw [totalSpan]
    apply ((totalSpan a).mp (labColumnTotal D)).mono
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p, v⟩, rfl⟩
    by_cases hp : code I p
    · change D.V p v ∈ Submodule.span ℂ (Set.range d)
      rw [← decoder_inverse D b hI hp v]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨(setLetter I p k, v), rfl⟩)
    · apply Submodule.subset_span
      exact ⟨(p, v), dite_eq_right hp⟩
  have hg : Matrix.gram ℂ a = Matrix.gram ℂ d := by
    ext ⟨p, v⟩ ⟨q, u⟩
    exact (decoder_gram D b hI p q v u).symm
  obtain ⟨U, hU⟩ := totalEquiv (labColumnTotal D) hd hg
  exact ⟨U, fun p v => hU (p, v)⟩

end QG.Scalar.Laboratory
