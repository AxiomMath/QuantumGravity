import QG.Scalar.Laboratory.Communication.WorkingSpace.FinitePlanePrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.OccupationSeries

/-! Quantitative occupation damping from a finite window of graph estimates. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory.PlaneDamping

open ScalarModel Spectral Canonical.InstalledSupply PlanePrice OccupationSeries

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]

/-- A power of the occupation multiplier uses precisely two field orders
per iteration, all with the same supplied quadrature price. -/
theorem power_price_finite (D : Columns x.H (ι → ℕ)) {E : Spectrum x.H} {Q P : ι → Spectrum x.H}
    (hE : E.nonnegative) (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
    {limit : ℕ} {C : ℝ} (hC : 1 ≤ C) (hQ : FieldPricesBelow E Q limit C) (hP : FieldPricesBelow E P limit C)
    (m q : ℕ) (hLimit : m + 2 * q ≤ limit) {v : x.H.E} {b : ℝ}
    (hv : E.graphBound (m + 2 * q : ℕ) v b) :
    ∃ z, E.graphBound m z ((1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) ^ q * b) ∧
      ∀ a, (D.V a).toContinuousLinearMap.adjoint z =
        wt a ^ q • (D.V a).toContinuousLinearMap.adjoint v := by
  let A : ℝ := 1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))
  change ∃ z, E.graphBound m z (A ^ q * b) ∧ _
  induction q generalizing m v b with
  | zero =>
    refine ⟨v, ?_, ?_⟩
    · simpa only [pow_zero, one_mul, Nat.mul_zero, Nat.add_zero] using hv
    · intro a
      simp only [pow_zero, one_smul]
  | succ q ih =>
    have hIndex : m + 2 * (q + 1) = (m + 2) + 2 * q := by omega
    have hv' : E.graphBound ((m + 2) + 2 * q : ℕ) v b := by rwa [← hIndex]
    obtain ⟨u, hu, hCoeffU⟩ := ih (m + 2) (hIndex ▸ hLimit) hv'
    obtain ⟨z, hz, hCoeffZ⟩ := PlaneNumber.one_price_finite D hE hL (m := m) hC (by omega) hQ hP hu
    have hz' : E.graphBound m z (A * (A ^ q * b)) := hz
    refine ⟨z, by simpa only [pow_succ', mul_assoc] using hz', ?_⟩
    intro a
    rw [hCoeffZ a, hCoeffU a, smul_smul, pow_succ']
    rfl

/-- The norm-bounded occupation witness used in the matrix-unit and
writer comparisons, obtained by taking output graph order zero. -/
theorem power_norm_finite (D : Columns x.H (ι → ℕ)) {E : Spectrum x.H} {Q P : ι → Spectrum x.H}
    (hE : E.nonnegative) (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
    {limit : ℕ} {C : ℝ} (hC : 1 ≤ C) (hQ : FieldPricesBelow E Q limit C) (hP : FieldPricesBelow E P limit C)
    (q : ℕ) (hLimit : 2 * q ≤ limit) {v : x.H.E} {b : ℝ} (hv : E.graphBound (2 * q : ℕ) v b) :
    ∃ z, ‖z‖ ≤ (1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) ^ q * b ∧
      ∀ a, (D.V a).toContinuousLinearMap.adjoint z =
        wt a ^ q • (D.V a).toContinuousLinearMap.adjoint v := by
  obtain ⟨z, ⟨u, hu, hNorm⟩, hCoeff⟩ := power_price_finite D hE hL hC hQ hP 0 q
    (by simpa only [zero_add] using hLimit) (by simpa only [zero_add] using hv)
  have he : z = u := (powerZero E z u).mp (by simpa only [Nat.cast_zero] using hu)
  exact ⟨z, he ▸ hNorm, hCoeff⟩

end QG.Scalar.Measurements.Laboratory.PlaneDamping
