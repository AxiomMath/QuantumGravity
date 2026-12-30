import QG.Scalar.Laboratory.Communication.WorkingSpace.OccupationSeries

/-! Square-summable graph outputs on all vacuum reset legs. -/

noncomputable section
open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory.ResetGraph

open ScalarModel Recognition Canonical.InstalledSupply OccupationSeries

variable {ι : Type} [Fintype ι] {H : Hilbert}

def squareFactor (ι : Type) [Fintype ι] : ℝ :=
  ∑' a : ι → ℕ, decay a ^ 2

theorem decay_sq_summable : Summable (fun a : ι → ℕ => decay a ^ 2) :=
  .of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun a => by
      rw [pow_two]
      exact mul_le_of_le_one_right (decay_nonneg a) (decay_le_one a))
    decay_summable

variable {E : Spectrum H} {D : Columns H (ι → ℕ)} {m d : ℕ}
  {C B : ℝ} {v z : H.E}

theorem reset_price (hC : 0 ≤ C) (hUnits : UnitPrices E D m d C)
    (hz : E.graphBound m z B) (hDamp : Damped D d v z) (a : ι → ℕ) :
    E.graphBound m (matrixUnit D 0 a v) (C * B * decay a) := by
  have h := term_price hC hUnits hz hDamp (a := 0) (b := a) (K := 1)
    (by simpa only [wt_zero, one_mul] using wt_ge_one a)
  simpa only [one_pow, one_mul] using h

/-- The square-sum of the output graph norms is bounded by an explicit
multiple of `(C * B)^2`, uniformly in the columns and input vector. -/
theorem summable_square (hC : 0 ≤ C) (hUnits : UnitPrices E D m d C)
    (hz : E.graphBound m z B) (hDamp : Damped D d v z) :
    ∃ y : (ι → ℕ) → H.E, (∀ a, Graph (E.power m) (matrixUnit D 0 a v) (y a)) ∧
      (∀ a, ‖y a‖ ≤ C * B * decay a) ∧ Summable (fun a => ‖y a‖ ^ 2) ∧
      (∑' a, ‖y a‖ ^ 2) ≤ squareFactor ι * (C * B) ^ 2 := by
  choose y hy hNorm using reset_price hC hUnits hz hDamp
  have hMajorant : Summable (fun a : ι → ℕ => (C * B) ^ 2 * decay a ^ 2) :=
    decay_sq_summable.mul_left _
  have hSq (a : ι → ℕ) : ‖y a‖ ^ 2 ≤ (C * B) ^ 2 * decay a ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hNorm a) _
  have hSum : Summable (fun a => ‖y a‖ ^ 2) :=
    .of_nonneg_of_le (fun _ => sq_nonneg _) hSq hMajorant
  refine ⟨y, hy, hNorm, hSum, (hSum.tsum_le_tsum hSq hMajorant).trans_eq ?_⟩
  rw [tsum_mul_left, squareFactor, mul_comm]

variable {c : Constants} {x : Realized c} {E : Spectrum x.H}
  {D : Columns x.H (ι → ℕ)} {Q P : ι → Spectrum x.H}

/-- The uniform quadrature prices supply the damped vector at a common
input order for every reset leg. -/
theorem reset_orders (hE : E.nonnegative)
    (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
    (hQ : PlanePrice.FieldOrders E Q) (hP : PlanePrice.FieldOrders E P)
    (hUnits : ∀ m, ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ UnitPrices E D m d C) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∃ A : ℝ, 1 ≤ A ∧
      ∀ v b, E.graphBound n v b →
        ∃ y : (ι → ℕ) → x.H.E, (∀ a, Graph (E.power m) (matrixUnit D 0 a v) (y a)) ∧
          (∀ a, ‖y a‖ ≤ A * b * decay a) ∧ Summable (fun a => ‖y a‖ ^ 2) ∧
          (∑' a, ‖y a‖ ^ 2) ≤ squareFactor ι * (A * b) ^ 2 := by
  obtain ⟨d, C, hC, hU⟩ := hUnits m
  obtain ⟨n, hn, B, hB, hDamp⟩ := PlaneDamping.power_price D hE hL hQ hP m (dampingOrder ι d)
  refine ⟨n, hn, C * B, one_le_mul_of_one_le_of_one_le hC hB, ?_⟩
  intro v b hv
  obtain ⟨z, hz, hCoeff⟩ := hDamp v b hv
  simpa only [mul_assoc] using summable_square (zero_le_one.trans hC) hU hz hCoeff

end QG.Scalar.Measurements.Laboratory.ResetGraph
