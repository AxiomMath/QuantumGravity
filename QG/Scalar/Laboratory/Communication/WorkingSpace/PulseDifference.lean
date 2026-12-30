import QG.Scalar.Laboratory.Communication.WorkingSpace.PulsePrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.WriterTransfer

/-! Pulse comparisons retain the input occupation decay for both the
matrix-unit defect and the displacement defect. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.InstalledSupply OccupationSeries PlanePrice
open private writerComparison_inputs from QG.Scalar.Laboratory.Communication.WorkingSpace.WriterTransfer

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A common pulse index and coefficients separate the difference into the
matrix-unit comparison and a displacement comparison on the right column. -/
theorem pulseColumn_difference_le_decay (D' D : Columns x.H (ι → ℕ))
    {E' E : Spectrum x.H} (U : Unitary x.H x.H)
    (hE' : E'.nonnegative) (hE : E.nonnegative) {Q' P' Q P : ι → Spectrum x.H}
    (hL' : ∀ i, ladderAt D' (LinearIsometryEquiv.refl ℂ x.H.E) (Q' i) (P' i) i)
    (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
    (d : ℕ) {limit : ℕ} {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (hLimit : 2 * matrixDampingOrder ι d ≤ limit)
    (hQ' : FieldPricesBelow E' Q' limit C) (hP' : FieldPricesBelow E' P' limit C)
    (hQ : FieldPricesBelow E Q limit C) (hP : FieldPricesBelow E P limit C)
    (hU : ∀ ⦃v : x.H.E⦄ ⦃b : ℝ⦄, E.graphBound (2 * matrixDampingOrder ι d : ℕ) v b →
      E'.graphBound (2 * matrixDampingOrder ι d : ℕ) (U v) b)
    (hMatrix : ∀ a r : ι → ℕ, RowDifference E U 1 (δ * wt a ^ d * wt r ^ d)
      (matrixUnit D' a r) (matrixUnit D a r))
    {v u : x.H.E} (hv : E.graphBound (max 1 (2 * matrixDampingOrder ι d) : ℕ) v 1)
    {d₀ : ℕ} {C₀ B ζ : ℝ} (hC₀ : 0 ≤ C₀) (hUnits : UnitPrices E D 1 d₀ C₀)
    (hu : E.graphBound (1 : ℕ) u B) (hDamp : Damped D d₀ v u)
    (a : κ → ι → ℕ) (z : κ → ℂ) (W' W : Unitary x.H x.H)
    (hW : RowDifference E U 1 ζ (unitaryOp W') (unitaryOp W)) (b : ι → ℕ) :
    let A := (1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) ^ matrixDampingOrder ι d
    ‖pulseColumn D' a z W' (U v) b - U (pulseColumn D a z W v b)‖ ≤
      (pulseWeight a z d * Real.sqrt (2 * δ * A) + pulseWeight a z d₀ * ζ * C₀ * B) * decay b := by
  let A := (1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) ^ matrixDampingOrder ι d
  change _ ≤ (pulseWeight a z d * Real.sqrt (2 * δ * A) + pulseWeight a z d₀ * ζ * C₀ * B) * decay b
  obtain ⟨hMat, ⟨w', hw', hCoeff'⟩, ⟨w, hw, hCoeff⟩⟩ := writerComparison_inputs
    D' D U hE' hE hL' hL 1 d hC hLimit hQ' hP' hQ hP hU hMatrix hv
  change ‖w'‖ ≤ A * 1 at hw'
  change ‖w‖ ≤ A * 1 at hw
  rw [mul_one] at hw' hw
  have hCpos := (zero_le_one : (0 : ℝ) ≤ 1).trans hC
  have hA : 0 ≤ A := by unfold A; positivity
  let T (k : κ) := matrixUnit D (a k) b v
  let T' (k : κ) := matrixUnit D' (a k) b (U v)
  have hUnit (k : κ) : ‖T' k - U (T k)‖ ≤ Real.sqrt (2 * δ * A) * wt (a k) ^ d * decay b := by
    have hPoly := hMat (a k) b
    simp only [mul_one] at hPoly
    exact matrixUnit_difference_le_decay D' D U v d hδ hA (wt_ge_one (a k))
      (le_mul_of_one_le_right (wt_pos (a k)).le (wt_ge_one b)) hPoly
      (columnCoeff_norm_le_of_damped hw' hCoeff' b) (columnCoeff_norm_le_of_damped hw hCoeff b)
  have hTerm (k : κ) :
      ‖W' (T' k) - U (W (T k))‖ ≤
        (Real.sqrt (2 * δ * A) * wt (a k) ^ d + ζ * (wt (a k) ^ d₀ * (C₀ * B))) * decay b := by
    have hGraph := term_price hC₀ hUnits hu hDamp
      (le_mul_of_one_le_right (wt_pos (a k)).le (wt_ge_one b))
    have hDisp := hW hGraph
    change ‖W' (U (T k)) - U (W (T k))‖ ≤ _ at hDisp
    calc
      _ ≤ ‖W' (T' k) - W' (U (T k))‖ + ‖W' (U (T k)) - U (W (T k))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖T' k - U (T k)‖ + ‖W' (U (T k)) - U (W (T k))‖ := by
        rw [← map_sub, W'.norm_map]
      _ ≤ (Real.sqrt (2 * δ * A) * wt (a k) ^ d * decay b) +
          ζ * (wt (a k) ^ d₀ * (C₀ * B) * decay b) := add_le_add (hUnit k) hDisp
      _ = _ := by ring
  change ‖(∑ k, z k • W' (T' k)) - U (∑ k, z k • W (T k))‖ ≤ _
  simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  calc
    _ ≤ ∑ k, ‖z k • (W' (T' k) - U (W (T k)))‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖z k‖ *
        ((Real.sqrt (2 * δ * A) * wt (a k) ^ d + ζ * (wt (a k) ^ d₀ * (C₀ * B))) * decay b) := by
      exact Finset.sum_le_sum fun k _ => (norm_smul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hTerm k) (norm_nonneg _))
    _ = _ := by
      simp only [pulseWeight, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring

end QG.Scalar.Measurements.Laboratory
