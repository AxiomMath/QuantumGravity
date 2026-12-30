import QG.Scalar.Laboratory.Controls.WorkingCorrection

/-! The real momentum correction stays within the scalar or tensor block
of each working or spare slot. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Laboratory
open ScalarModel Boson Canonical.InstalledSupply

private theorem pair_zero_scalar_tensor {f g : Amp} (hf : ScalarOnly f) (hg : TensorOnly g) :
    pairAmp f g = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hf, hg] with k hfk hgk
  refine Finset.sum_eq_zero fun a _ => ?_
  cases a with
  | inl ij =>
    rcases ij with ⟨i, j⟩
    change conj (f k (tt i j)) * g k (tt i j) = 0
    rw [hfk i j, map_zero, zero_mul]
  | inr u =>
    cases u
    change conj (f k sc) * g k sc = 0
    rw [hgk, mul_zero]

private theorem inverse_respects_blocks {ι : Type} [Fintype ι] (b : ι → Bool)
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (h : ∀ i j, b i ≠ b j → A i j = 0) :
    ∀ i j, b i ≠ b j → A⁻¹ i j = 0 := by
  let d (i : ι) : ℝ := if b i then 1 else 0
  let D := Matrix.diagonal d
  have hD : D * A = A * D := by
    ext i j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases e : b i = b j
    · rw [show d i = d j by simp only [d, e], mul_comm]
    · rw [h i j e, zero_mul, mul_zero]
  have hInv : D * A⁻¹ = A⁻¹ * D := by
    calc
      D * A⁻¹ = A⁻¹ * (A * D) * A⁻¹ := by
        rw [← mul_assoc A⁻¹ A D, Matrix.nonsing_inv_mul _ hA, one_mul]
      _ = A⁻¹ * (D * A) * A⁻¹ := by rw [hD]
      _ = A⁻¹ * D := by
        rw [← mul_assoc A⁻¹ D A, mul_assoc (A⁻¹ * D), Matrix.mul_nonsing_inv _ hA, mul_one]
  intro i j e
  have hv := congrFun (congrFun hInv i) j
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at hv
  cases hi : b i <;> cases hj : b j <;> simp_all [d]

/-- No scalar-to-tensor or tensor-to-scalar momentum is introduced by
the exact correction. The spectral Gram here uses the full Lebesgue
pairing on the cutoff working and spare amplitudes. -/
theorem correctMomentum_species {ι : Type} [Fintype ι] (b : ι → Bool) (q p : ι → Amp)
    (h : ∀ i : ι, if b i then ScalarOnly (q i) ∧ ScalarOnly (p i)
      else TensorOnly (q i) ∧ TensorOnly (p i))
    (hG : IsUnit (workingGram q p).det) :
    ∀ j : ι, if b j then ScalarOnly (q j) ∧ ScalarOnly (correctMomentum q p j)
      else TensorOnly (q j) ∧ TensorOnly (correctMomentum q p j) := by
  let G := workingGram q p
  have hS (i : ι) (e : b i = true) : ScalarOnly (q i) ∧ ScalarOnly (p i) :=
    by simpa only [e, ite_true] using h i
  have hT (i : ι) (e : b i = false) : TensorOnly (q i) ∧ TensorOnly (p i) :=
    by simpa only [e, Bool.false_eq_true, ite_false] using h i
  have hBlocks (i j : ι) (e : b i ≠ b j) : G i j = 0 := by
    change 2 * (pairAmp (q i) (p j)).im = 0
    cases hi : b i <;> cases hj : b j
    · exact (e (hi.trans hj.symm)).elim
    · rw [← pair_conj, pair_zero_scalar_tensor (hS j hj).2 (hT i hi).1, map_zero]
      simp
    · rw [pair_zero_scalar_tensor (hS i hi).1 (hT j hj).2]
      simp
    · exact (e (hi.trans hj.symm)).elim
  have hInv := inverse_respects_blocks b hG hBlocks
  intro j
  cases e : b j
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨(hT j e).1, ?_⟩
    have hz : ∀ᶠ k in ae (volume : Measure Space3), ∀ i : ι, b i = false → p i k sc = 0 := by
      apply eventually_all.mpr
      intro i
      by_cases ei : b i = false
      · exact ((hT i ei).2).mono fun _ hzero _ => hzero
      · exact Eventually.of_forall fun _ hfalse => (ei hfalse).elim
    filter_upwards [hz] with k hk
    change (∑ i, G⁻¹ i j • p i) k sc = 0
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ei : b i = false
    · rw [hk i ei, mul_zero]
    · rw [hInv i j (by simpa only [e] using ei), Complex.ofReal_zero, zero_mul]
  · simp only [ite_true]
    refine ⟨(hS j e).1, ?_⟩
    have hz : ∀ᶠ k in ae (volume : Measure Space3), ∀ i : ι, b i = true → ∀ a l, p i k (tt a l) = 0 := by
      apply eventually_all.mpr
      intro i
      by_cases ei : b i = true
      · exact ((hS i ei).2).mono fun _ hzero _ => hzero
      · exact Eventually.of_forall fun _ htrue => (ei htrue).elim
    filter_upwards [hz] with k hk a l
    change (∑ i, G⁻¹ i j • p i) k (tt a l) = 0
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ei : b i = true
    · rw [hk i ei a l, mul_zero]
    · rw [hInv i j (by simpa only [e] using ei), Complex.ofReal_zero, zero_mul]

private theorem scalarOnly_cut {c : Constants} {χ : ℝ → ℝ} {f : Amp} (h : ScalarOnly f) :
    ScalarOnly (cutAmp c χ f) :=
  h.mono fun k hk i j => by simp [cutAmp, weightedAmp, hk i j]

private theorem tensorOnly_cut {c : Constants} {χ : ℝ → ℝ} {f : Amp} (h : TensorOnly f) :
    TensorOnly (cutAmp c χ f) :=
  h.mono fun k hk => by simp [cutAmp, weightedAmp, hk]

/-- The species implications of the installed frame hold for the
cutoff and exact working correction of any pure canonical bank. -/
theorem correctMomentum_cut_species {c : Constants} {ι : Type} [Fintype ι]
    (q p : ι → Amp) {χ : ℝ → ℝ} (h : Shift q p)
    (hPure : ∀ i, (ScalarOnly (q i) ∧ ScalarOnly (p i)) ∨ (TensorOnly (q i) ∧ TensorOnly (p i)))
    (hG : IsUnit (workingGram (cutAmp c χ ∘ q) (cutAmp c χ ∘ p)).det) :
    ∀ i,
      ((ScalarOnly (q i) ∧ ScalarOnly (p i)) → ScalarOnly (cutAmp c χ (q i)) ∧
        ScalarOnly (correctMomentum (cutAmp c χ ∘ q) (cutAmp c χ ∘ p) i)) ∧
      ((TensorOnly (q i) ∧ TensorOnly (p i)) → TensorOnly (cutAmp c χ (q i)) ∧
        TensorOnly (correctMomentum (cutAmp c χ ∘ q) (cutAmp c χ ∘ p) i)) := by
  let b (i : ι) : Bool := decide (ScalarOnly (q i) ∧ ScalarOnly (p i))
  have hB (i : ι) : if b i then ScalarOnly (cutAmp c χ (q i)) ∧ ScalarOnly (cutAmp c χ (p i))
      else TensorOnly (cutAmp c χ (q i)) ∧ TensorOnly (cutAmp c χ (p i)) := by
    by_cases hi : ScalarOnly (q i) ∧ ScalarOnly (p i)
    · simpa [b, hi] using And.intro (scalarOnly_cut (c := c) (χ := χ) hi.1) (scalarOnly_cut hi.2)
    · have ht := (hPure i).resolve_left hi
      simpa [b, hi] using And.intro (tensorOnly_cut (c := c) (χ := χ) ht.1) (tensorOnly_cut ht.2)
  have hc := correctMomentum_species b (cutAmp c χ ∘ q) (cutAmp c χ ∘ p) hB hG
  intro i
  refine ⟨fun hs => ?_, fun ht => ?_⟩
  · simpa [b, hs] using hc i
  · have hn : ¬ (ScalarOnly (q i) ∧ ScalarOnly (p i)) := by
      intro hs
      have hnz := (h.2 i i).2.2
      rw [pair_zero_scalar_tensor hs.1 ht.2] at hnz
      norm_num at hnz
    simpa [b, hn] using hc i

end QG.Scalar.Laboratory
