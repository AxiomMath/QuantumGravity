import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleDamping

/-! A uniform polynomial allowance for both directions of a writer. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Fields Canonical.InstalledSupply OccupationSeries PlanePrice

set_option autoImplicit false

/-- The same exponent and input order price physical and free writers,
including their adjoints, on the given axis budgets. -/
theorem eventually_writerPrices {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (w : Field x) (ι : Type) [Fintype ι] (m : ℕ) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ {q p : ι → Amp},
      AxisBudget j (2*priceDepth ι m+3) q → AxisBudget j (2*priceDepth ι m+3) p →
      ∀ (D : Columns x.H (ι → ℕ)) (W : Op x.H), WriterGraph.Supported D W →
        (PhysicalLadders w j q p D →
          RowPrice (physicalSpectrum x S) (priceDepth ι m) m ((j : ℝ)^d) W ∧
          RowPrice (physicalSpectrum x S) (priceDepth ι m) m ((j : ℝ)^d) W.adjoint) ∧
        (FreeLadders w q p D →
          RowPrice (S.jointEnergy c.hbar 1) (priceDepth ι m) m ((j : ℝ)^d) W ∧
          RowPrice (S.jointEnergy c.hbar 1) (priceDepth ι m) m ((j : ℝ)^d) W.adjoint) := by
  let u := unitDegree ι m
  let k := dampingOrder ι u
  obtain ⟨a, hUnits⟩ := eventually_unitPrices A S B hx w ι m
  obtain ⟨b, hFields⟩ := eventually_fieldPrices A S B hx w (priceDepth ι m)
  obtain ⟨d, hCost⟩ := ((PolynomialPrice.const (WriterGraph.factor ι u)).mul
    ((PolynomialPrice.monomial a).mul (dampingCost_polynomial ι b k))).bound
  refine ⟨d, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hUnits, hFields, hCost]
    with j hj hU hF hPrice
  intro q p hq hp D W hW
  have hDepth : m ≤ priceDepth ι m := Nat.le_add_right _ _
  have hLower : 2*m+3 ≤ 2*priceDepth ι m+3 := by omega
  have hC : 1 ≤ (j : ℝ)^b := one_le_pow₀ (by exact_mod_cast hj)
  have hUnit := hU (hq.lower hLower) (hp.lower hLower) D
  have price {E : Spectrum x.H} (hE : E.nonnegative) {Q P : ι → Spectrum x.H}
      (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
      (hQ : FieldPricesBelow E Q (priceDepth ι m) ((j : ℝ)^b))
      (hP : FieldPricesBelow E P (priceDepth ι m) ((j : ℝ)^b))
      (hUnit' : UnitPrices E D m u ((j : ℝ)^a)) :
      RowPrice E (priceDepth ι m) m ((j : ℝ)^d) W ∧
        RowPrice E (priceDepth ι m) m ((j : ℝ)^d) W.adjoint := by
    obtain ⟨hFor, hAdj⟩ := WriterGraph.rowPrice_finite D hE hL m u hC
      (show m+2*k ≤ priceDepth ι m from le_rfl) hQ hP hUnit' hW
    exact ⟨hFor.mono_const hPrice, hAdj.mono_const hPrice⟩
  exact ⟨fun hD => price (physicalSpectrum_nonnegative x S) hD.2 (hF hq).1 (hF hp).1 (hUnit.1 hD),
    fun hD => price (S.joint_nonnegative c.quantum zero_le_one) hD.2 (hF hq).2 (hF hp).2 (hUnit.2 hD)⟩

end QG.Scalar.Measurements.Laboratory
