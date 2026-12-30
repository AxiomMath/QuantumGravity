import QG.Scalar.Laboratory.Communication.Probes.PlaneNumber

/-! Fixed-order quadrature combinations and one occupation step. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.InstalledSupply PlanePrice

set_option autoImplicit false

/-- A fixed price for each one-order field application below the cutoff. -/
def PlanePrice.FieldPricesBelow {H : Hilbert} {ι : Type} (E : Spectrum H) (Q : ι → Spectrum H)
    (limit : ℕ) (C : ℝ) : Prop :=
  ∀ t : ℕ, t < limit → ∀ i v b, E.graphBound (t + 1 : ℕ) v b →
    ∃ u, Graph (Q i).operator v u ∧ E.graphBound t u (C * b)

/-- Both normalized combinations use one order and have a common cost
of twice the quadrature price. -/
theorem PlanePrice.combination_price_finite {H : Hilbert} {ι : Type} {E : Spectrum H}
    {Q P : ι → Spectrum H} {limit m : ℕ} {C : ℝ} (hC : 1 ≤ C) (hm : m < limit)
    (hQ : FieldPricesBelow E Q limit C) (hP : FieldPricesBelow E P limit C)
    (i : ι) {v : H.E} {b : ℝ} (hv : E.graphBound (m + 1 : ℕ) v b) :
    ∃ u w, Graph (Q i).operator v u ∧ Graph (P i).operator v w ∧
      ∀ σ : ℂ, ‖σ‖ = 1 → E.graphBound m (combine σ u w) ((2 * C) * b) := by
  obtain ⟨u, hu, hBu⟩ := hQ m hm i v b hv
  obtain ⟨w, hw, hBw⟩ := hP m hm i v b hv
  refine ⟨u, w, hu, hw, fun σ hσ => ?_⟩
  have hs : 0 < Real.sqrt 2 := by positivity
  have hSqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2))
  have hi : (Real.sqrt 2)⁻¹ ≤ 1 := (inv_anti₀ zero_lt_one hSqrt).trans_eq inv_one
  have hW := bound_smul σ hBw
  rw [hσ, one_mul] at hW
  have hScaled := bound_smul ((Real.sqrt 2)⁻¹ : ℝ) (bound_add hBu hW)
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), ← add_mul, ← two_mul] at hScaled
  change E.graphBound m (combine σ u w) _ at hScaled
  exact bound_enlarge hScaled (mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hC)) (bound_nonneg hv)) hi)

/-- One application of the occupation weight uses the two adjacent field
estimates at `m` and `m + 1`. -/
theorem PlaneNumber.one_price_finite {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
    (D : Columns x.H (ι → ℕ)) {E : Spectrum x.H} {Q P : ι → Spectrum x.H}
    (hE : E.nonnegative) (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
    {limit m : ℕ} {C : ℝ} (hC : 1 ≤ C) (hm : m + 2 ≤ limit)
    (hQ : FieldPricesBelow E Q limit C) (hP : FieldPricesBelow E P limit C)
    {v : x.H.E} {b : ℝ} (hv : E.graphBound (m + 2 : ℕ) v b) :
    ∃ z, E.graphBound m z ((1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) * b) ∧
      ∀ a, (D.V a).toContinuousLinearMap.adjoint z =
        (1 + ∑ i, (a i : ℝ)) • (D.V a).toContinuousLinearMap.adjoint v := by
  classical
  have hAxis (i : ι) : ∃ z, E.graphBound m z (((2 * C) * (2 * C)) * b) ∧
      ∀ a, (D.V a).toContinuousLinearMap.adjoint z =
        (a i : ℝ) • (D.V a).toContinuousLinearMap.adjoint v := by
    obtain ⟨qv, pv, hqv, hpv, hLower⟩ := combination_price_finite hC (m := m + 1) (by omega) hQ hP i hv
    obtain ⟨qu, pu, hqu, hpu, hRaise⟩ := combination_price_finite hC (m := m) (by omega) hQ hP i
      (hLower Complex.I Complex.norm_I)
    refine ⟨combine (-Complex.I) qu pu, ?_, number_coefficient D i (hL i) hqv hpv hqu hpu⟩
    simpa only [mul_assoc, norm_neg, Complex.norm_I] using hRaise (-Complex.I) (by rw [norm_neg, Complex.norm_I])
  choose z hz hCoeff using hAxis
  refine ⟨v + ∑ i, z i, ?_, ?_⟩
  · have hv0 := bound_lower hE (show m ≤ m + 2 by omega) hv
    have hsum := bound_sum Finset.univ z (fun _ => ((2 * C) * (2 * C)) * b) (fun i _ => hz i)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul, one_mul, mul_assoc] using
      bound_add hv0 hsum
  · intro a
    simp only [map_add, map_sum, hCoeff, add_smul, one_smul, Finset.sum_smul]

end QG.Scalar.Measurements.Laboratory
