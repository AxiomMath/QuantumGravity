import QG.Scalar.Scattering.Trees.Vertices.Coefficients

noncomputable section
open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι V W : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem coordinateDerivative_monomial (i : ι) (B : Finset ι) (v : V) :
    coordinateDerivative i (fun t => (∏ j ∈ B, t j) • v) =
      if i ∈ B then fun t => (∏ j ∈ B.erase i, t j) • v else (0 : (ι → ℝ) → V) := by
  funext t
  have hj (j : ι) : HasFDerivAt (fun q : ι → ℝ => q j) (ContinuousLinearMap.proj j) t :=
    ((ContinuousLinearMap.proj j) : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hprod := HasFDerivAt.finsetProd (u := B) (fun j _ => hj j)
  have h := (hprod.smul_const v).fderiv
  change fderiv ℝ (fun t => (∏ j ∈ B, t j) • v) t = _ at h
  rw [coordinateDerivative, h]
  simp only [ContinuousLinearMap.smulRight_apply, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply]
  by_cases hi : i ∈ B
  · rw [ite_eq_left hi, Finset.sum_eq_single_of_mem i hi]
    · simp only [Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
  · rw [ite_eq_right hi, Finset.sum_eq_zero]
    · exact zero_smul ℝ v
    · intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [Pi.single_eq_of_ne hji]

private theorem fold_coordinateDerivative_monomial (l : List ι) (hl : l.Nodup)
    (B : Finset ι) (v : V) :
    l.foldr coordinateDerivative (fun t => (∏ j ∈ B, t j) • v) =
      if l.toFinset ⊆ B then fun t => (∏ j ∈ B \ l.toFinset, t j) • v else (0 : (ι → ℝ) → V) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hin, hnodup⟩ := List.nodup_cons.mp hl
    simp only [List.foldr_cons, List.toFinset_cons, ih hnodup]
    have hsub : insert i l.toFinset ⊆ B ↔ i ∈ B ∧ l.toFinset ⊆ B :=
      Finset.insert_subset_iff
    by_cases ht : l.toFinset ⊆ B
    · have hmem : i ∈ B \ l.toFinset ↔ i ∈ B := by
        simp only [Finset.mem_sdiff, List.mem_toFinset, hin, not_false_eq_true, and_true]
      rw [ite_eq_left ht, coordinateDerivative_monomial]
      simp only [hmem, hsub, and_iff_left ht, Finset.sdiff_insert]
    · have hwrong : ¬ insert i l.toFinset ⊆ B := fun he => ht (hsub.mp he).2
      rw [ite_eq_right ht, ite_eq_right hwrong]
      funext t
      simp [coordinateDerivative]

/-- A square-free coefficient picks out exactly its own monomial. -/
theorem coefficient_monomial (A B : Finset ι) (v : V) :
    coefficient A (fun t => (∏ i ∈ B, t i) • v) = if A = B then v else 0 := by
  change (A.toList.foldr coordinateDerivative (fun t => (∏ i ∈ B, t i) • v)) 0 = _
  rw [fold_coordinateDerivative_monomial A.toList A.nodup_toList, Finset.toList_toFinset]
  by_cases hab : A ⊆ B
  · rw [ite_eq_left hab]
    by_cases hAB : A = B
    · simp [hAB]
    · obtain ⟨i, hi⟩ : (B \ A).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun hempty =>
          hAB (Finset.Subset.antisymm hab (Finset.sdiff_eq_empty_iff_subset.mp hempty))
      rw [ite_eq_right hAB, Finset.prod_eq_zero hi (show (0 : ι → ℝ) i = 0 from rfl), zero_smul]
  · rw [ite_eq_right hab, ite_eq_right (fun he => hab he.le)]
    rfl

private theorem fold_coordinateDerivative_clm (L : V →L[ℝ] W) (l : List ι) {f : (ι → ℝ) → V}
    {t : ι → ℝ} (hf : ContDiffAt ℝ (l.length : ℕ∞ω) f t) :
    l.foldr coordinateDerivative (fun q => L (f q)) t = L (l.foldr coordinateDerivative f t) := by
  induction l generalizing t with
  | nil => rfl
  | cons i l ih =>
    have htail : ContDiffAt ℝ 1 (l.foldr coordinateDerivative f) t :=
      contDiffAt_foldr_coordinateDerivative l (by
        simpa [Nat.cast_succ, add_comm] using hf)
    have hnear : ∀ᶠ q in 𝓝 t, ContDiffAt ℝ (l.length : ℕ∞ω) f q :=
      (hf.of_le (by simp)).eventually (by simp)
    have heq : l.foldr coordinateDerivative (fun q => L (f q)) =ᶠ[𝓝 t]
        fun q => L (l.foldr coordinateDerivative f q) := hnear.mono fun _ h => ih h
    have hd := L.hasFDerivAt.comp t (htail.differentiableAt one_ne_zero).hasFDerivAt
    simp only [List.foldr_cons, coordinateDerivative, heq.fderiv_eq]
    change fderiv ℝ (L ∘ l.foldr coordinateDerivative f) t (Pi.single i 1) = _
    rw [hd.fderiv]
    rfl

/-- Continuous real-linear maps commute with all the mixed coefficients. -/
theorem coefficient_clm (L : V →L[ℝ] W) (A : Finset ι) {f : (ι → ℝ) → V}
    (hf : ContDiffAt ℝ ∞ f 0) : coefficient A (fun t => L (f t)) = L (coefficient A f) :=
  fold_coordinateDerivative_clm L A.toList (hf.of_le (by simp))

end QG.Scalar.Scattering
