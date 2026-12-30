import QG.Scalar.Laboratory.Resets.ResetEnergyRows

/-! Energy change when only a fixed set of physical lowering rows changes. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace QG.Scalar.Laboratory

private theorem norm_sum_smul_sq {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (a : ι → ℂ) (v : ι → E) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * (∑ i ∈ s, ‖v i‖ ^ 2) := by
  have h : ‖∑ i ∈ s, a i • v i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖v i‖ := by
    simpa only [norm_smul] using norm_sum_le s (fun i => a i • v i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq s _ _)

/-- A unitary that leaves all field-lowering rows outside `s` unchanged up
to unitary transport has an energy bound with the Gram trace on `s`.
The Gram can couple every field row, and only the fixed changed directions
enter the error term. -/
theorem resetEnergyRows_headChange {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n r : ℕ} (G : Fin n → Fin n → ℂ) (C : Fin r → Fin n → ℂ)
    (hC : ∀ i j, G i j = ∑ k, conj (C k i) * C k j)
    (U : E ≃ₗᵢ[ℂ] E) (s : Finset (Fin n)) (v w d : Fin n → E)
    (hd : ∀ i ∉ s, d i = 0) (hw : ∀ i, w i = U (v i) + d i) :
    let energy (f : Fin n → E) := (∑ i, ∑ j, G i j * ⟪f i, f j⟫_ℂ).re
    energy w ≤ 2 * energy v + 2 * (∑ i ∈ s, (G i i).re) * (∑ i ∈ s, ‖d i‖ ^ 2) := by
  intro energy
  have hdiag (i : Fin n) : (G i i).re = ∑ k, ‖C k i‖ ^ 2 := by
    rw [hC, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => by
      change RCLike.re (conj (C k i) * C k i) = _
      simpa only [RCLike.inner_apply'] using
        (norm_sq_eq_re_inner (𝕜 := ℂ) (x := C k i)).symm
  let b (k : Fin r) := ∑ i ∈ s, C k i • d i
  have hrow (k : Fin r) : (∑ i, C k i • w i) = U (∑ i, C k i • v i) + b k := by
    simp only [hw, smul_add, Finset.sum_add_distrib, map_sum, map_smul]
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hd i hi, smul_zero]).symm
  have hb : (∑ k, ‖b k‖ ^ 2) ≤ (∑ i ∈ s, (G i i).re) * (∑ i ∈ s, ‖d i‖ ^ 2) := by
    calc
      _ ≤ ∑ k, (∑ i ∈ s, ‖C k i‖ ^ 2) * (∑ i ∈ s, ‖d i‖ ^ 2) :=
        Finset.sum_le_sum fun k _ => norm_sum_smul_sq s (C k) d
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_comm]; simp only [hdiag]
  have he (f : Fin n → E) : energy f = ∑ k, ‖∑ i, C k i • f i‖ ^ 2 :=
    resetEnergyRows_norm G C hC f
  calc
    energy w ≤ ∑ k, 2 * (‖∑ i, C k i • v i‖ ^ 2 + ‖b k‖ ^ 2) := by
      rw [he]
      apply Finset.sum_le_sum
      intro k _
      rw [hrow]
      let x := U (∑ i, C k i • v i)
      change ‖x + b k‖ ^ 2 ≤ _
      have hx : ‖x‖ = ‖∑ i, C k i • v i‖ := U.norm_map _
      rw [← hx]
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x (b k)) 2
      nlinarith only [h, sq_nonneg (‖x‖ - ‖b k‖)]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← he]
      linarith only [hb]

end QG.Scalar.Laboratory
