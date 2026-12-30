import QG.Scalar.Laboratory.Communication.WorkingSpace.FiniteDamping
import QG.Scalar.Laboratory.Communication.WorkingSpace.WriterGraph

/-! A finite range of field prices gives explicit ordinary writer prices. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition Canonical.InstalledSupply OccupationSeries PlanePrice

set_option autoImplicit false

/-- A supported writer and its adjoint have the same explicit graph price
when the finite field estimates cover the required damping order. -/
theorem WriterGraph.rowPrice_finite {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
    (D : Columns x.H (ι → ℕ)) {E : Spectrum x.H} {Q P : ι → Spectrum x.H}
    (hE : E.nonnegative) (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
    (m d : ℕ) {limit : ℕ} {C B : ℝ} (hC : 1 ≤ C) (hLimit : m + 2 * dampingOrder ι d ≤ limit)
    (hQ : FieldPricesBelow E Q limit C) (hP : FieldPricesBelow E P limit C)
    (hUnits : UnitPrices E D m d B) {W : Op x.H} (hW : Supported D W) :
    RowPrice E (m + 2 * dampingOrder ι d) m
      (factor ι d * (B * (1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) ^ dampingOrder ι d)) W ∧
    RowPrice E (m + 2 * dampingOrder ι d) m
      (factor ι d * (B * (1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) ^ dampingOrder ι d)) W.adjoint := by
  have hZero : E.graphBound m 0 1 := ⟨0, graphMem.mpr (E.power m).graph.zero_mem, by simp⟩
  have hB : 0 ≤ B := by
    simpa only [wt_zero, one_pow, mul_one] using bound_nonneg (hUnits 0 0 hZero)
  let A : ℝ := (1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) ^ dampingOrder ι d
  have hBoth {v : x.H.E} {b : ℝ} (hv : E.graphBound (m + 2 * dampingOrder ι d : ℕ) v b) :
      E.graphBound m (W v) ((factor ι d * (B * A)) * b) ∧
      E.graphBound m (W.adjoint v) ((factor ι d * (B * A)) * b) := by
    obtain ⟨z, hz, hCoeff⟩ := PlaneDamping.power_price_finite D hE hL hC hQ hP m (dampingOrder ι d) hLimit hv
    simpa only [A, mul_assoc] using graph_bounds hB hUnits hz hCoeff hW
  exact ⟨fun {v b} hv => (hBoth hv).1, fun {v b} hv => (hBoth hv).2⟩

end QG.Scalar.Measurements.Laboratory
