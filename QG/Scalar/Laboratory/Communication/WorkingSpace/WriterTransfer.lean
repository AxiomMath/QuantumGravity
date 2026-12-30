import QG.Scalar.Laboratory.Communication.WorkingSpace.FiniteDamping
import QG.Scalar.Laboratory.Communication.WorkingSpace.WriterDifference
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowDifference
import QG.Scalar.Laboratory.Communication.WorkingSpace.ResetGraph

/-! Writer and reset comparisons from finite field prices and matrix-unit defects. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.InstalledSupply OccupationSeries PlanePrice

set_option autoImplicit false

private theorem sqrt_damped_budget {δ A b : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hb : 0 ≤ b) :
    Real.sqrt (2 * (δ * b) * (A * b)) = Real.sqrt (2 * δ * A) * b := by
  rw [show 2 * (δ * b) * (A * b) = (2 * δ * A) * b ^ 2 by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * δ * A), Real.sqrt_sq hb]

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
  (D' D : Columns x.H (ι → ℕ)) {E' E : Spectrum x.H} (U : Unitary x.H x.H)
  (hE' : E'.nonnegative) (hE : E.nonnegative) {Q' P' Q P : ι → Spectrum x.H}
  (hL' : ∀ i, ladderAt D' (LinearIsometryEquiv.refl ℂ x.H.E) (Q' i) (P' i) i)
  (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
  (n d : ℕ) {limit : ℕ} {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ)
  (hLimit : 2 * matrixDampingOrder ι d ≤ limit)
  (hQ' : FieldPricesBelow E' Q' limit C) (hP' : FieldPricesBelow E' P' limit C)
  (hQ : FieldPricesBelow E Q limit C) (hP : FieldPricesBelow E P limit C)
  (hU : ∀ ⦃v : x.H.E⦄ ⦃b : ℝ⦄, E.graphBound (2 * matrixDampingOrder ι d : ℕ) v b →
    E'.graphBound (2 * matrixDampingOrder ι d : ℕ) (U v) b)
  (hMatrix : ∀ a r : ι → ℕ, RowDifference E U n (δ * wt a ^ d * wt r ^ d) (matrixUnit D' a r) (matrixUnit D a r))

include hE' hE hL' hL hC hLimit hQ' hP' hQ hP hU hMatrix in
private theorem writerComparison_inputs {v : x.H.E} {b : ℝ}
    (hv : E.graphBound (max n (2 * matrixDampingOrder ι d) : ℕ) v b) :
    let k := matrixDampingOrder ι d
    let A := (1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) ^ k
    (∀ a r, ‖matrixUnit D' a r (U v) - U (matrixUnit D a r v)‖ ≤ (δ * b) * wt a ^ d * wt r ^ d) ∧
    (∃ z : x.H.E, ‖z‖ ≤ A * b ∧ ∀ r, (D'.V r).toContinuousLinearMap.adjoint z =
      wt r ^ k • (D'.V r).toContinuousLinearMap.adjoint (U v)) ∧
    (∃ z : x.H.E, ‖z‖ ≤ A * b ∧ ∀ r, (D.V r).toContinuousLinearMap.adjoint z =
      wt r ^ k • (D.V r).toContinuousLinearMap.adjoint v) := by
  have hvDamp := bound_lower hE (le_max_right n (2 * matrixDampingOrder ι d)) hv
  have hvUnit := bound_lower hE (le_max_left n (2 * matrixDampingOrder ι d)) hv
  refine ⟨?_, PlaneDamping.power_norm_finite D' hE' hL' hC hQ' hP' _ hLimit (hU hvDamp),
    PlaneDamping.power_norm_finite D hE hL hC hQ hP _ hLimit hvDamp⟩
  intro a r
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hMatrix a r hvUnit

include hE' hE hL' hL hC hδ hLimit hQ' hP' hQ hP hU hMatrix in
/-- Two matched writer actions and their adjoints inherit the matrix-unit
comparison once the same finite damping cost is available on both sides. -/
theorem WriterGraph.rowDifference_finite {W' W : Op x.H} {f : (ι → ℕ) → ι → ℕ}
    (hf : WeightControlled f)
    (hW' : ∀ a u, W' (D'.V a u) = D'.V (f a) u)
    (hW : ∀ a u, W (D.V a u) = D.V (f a) u) :
    let k := matrixDampingOrder ι d
    let A := (1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) ^ k
    RowDifference E U (max n (2 * k)) (Real.sqrt (2 * δ * A) * factor ι d) W' W ∧
    RowDifference E U (max n (2 * k)) (Real.sqrt (2 * δ * A) * factor ι d) W'.adjoint W.adjoint := by
  let k := matrixDampingOrder ι d
  let A : ℝ := (1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) ^ k
  have hC0 := zero_le_one.trans hC
  have hA : 0 ≤ A := by unfold A; positivity
  have hBoth {v : x.H.E} {b : ℝ} (hv : E.graphBound (max n (2 * k) : ℕ) v b) :
      ‖W' (U v) - U (W v)‖ ≤ (Real.sqrt (2 * δ * A) * factor ι d) * b ∧
      ‖W'.adjoint (U v) - U (W.adjoint v)‖ ≤ (Real.sqrt (2 * δ * A) * factor ι d) * b := by
    obtain ⟨hMat, hLeft, hRight⟩ := writerComparison_inputs D' D U hE' hE hL' hL n d hC hLimit
      hQ' hP' hQ hP hU hMatrix hv
    have hb := bound_nonneg hv
    have h := difference_bounds D' D U v d (mul_nonneg hδ hb) hf hW' hW hMat hLeft hRight
    have hScale : Real.sqrt (2 * (δ * b) * (A * b)) = Real.sqrt (2 * δ * A) * b :=
      sqrt_damped_budget hδ hA hb
    rw [hScale, mul_right_comm (Real.sqrt (2 * δ * A)) b (factor ι d)] at h
    exact h
  exact ⟨fun {v b} hv => (hBoth hv).1, fun {v b} hv => (hBoth hv).2⟩

include hE' hE hL' hL hC hδ hLimit hQ' hP' hQ hP hU hMatrix in
/-- The errors of all matrix units with one fixed target address are
square summable, with the target dependence carried by its weight. -/
theorem ResetGraph.matrixUnit_difference_square_finite (a : ι → ℕ) {v : x.H.E} {b : ℝ}
    (hv : E.graphBound (max n (2 * matrixDampingOrder ι d) : ℕ) v b) :
    let k := matrixDampingOrder ι d
    let A := (1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) ^ k
    Summable (fun r => ‖matrixUnit D' a r (U v) - U (matrixUnit D a r v)‖ ^ 2) ∧
      (∑' r, ‖matrixUnit D' a r (U v) - U (matrixUnit D a r v)‖ ^ 2) ≤
        squareFactor ι * (Real.sqrt (2 * δ * A) * wt a ^ d * b) ^ 2 := by
  let k := matrixDampingOrder ι d
  let A : ℝ := (1 + (Fintype.card ι : ℝ) * ((2 * C) * (2 * C))) ^ k
  let T := Real.sqrt (2 * δ * A) * wt a ^ d * b
  obtain ⟨hMat, ⟨z', hz', hCoeff'⟩, ⟨z, hz, hCoeff⟩⟩ :=
    writerComparison_inputs D' D U hE' hE hL' hL n d hC hLimit hQ' hP' hQ hP hU hMatrix hv
  have hb := bound_nonneg hv
  have hC0 := zero_le_one.trans hC
  have hA : 0 ≤ A := by unfold A; positivity
  have hPoint (r : ι → ℕ) : ‖matrixUnit D' a r (U v) - U (matrixUnit D a r v)‖ ≤ T * decay r := by
    have h := matrixUnit_difference_le_decay D' D U v d (mul_nonneg hδ hb) (mul_nonneg hA hb)
      (wt_ge_one a) (le_mul_of_one_le_right (wt_pos a).le (wt_ge_one r)) (hMat a r)
      (columnCoeff_norm_le_of_damped hz' hCoeff' r) (columnCoeff_norm_le_of_damped hz hCoeff r)
    have hScale : Real.sqrt (2 * (δ * b) * (A * b)) = Real.sqrt (2 * δ * A) * b :=
      sqrt_damped_budget hδ hA hb
    rw [hScale, mul_right_comm (Real.sqrt (2 * δ * A)) b (wt a ^ d)] at h
    exact h
  have hSq (r : ι → ℕ) : ‖matrixUnit D' a r (U v) - U (matrixUnit D a r v)‖ ^ 2 ≤ T ^ 2 * decay r ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hPoint r) _
  have hMajorant : Summable (fun r : ι → ℕ => T ^ 2 * decay r ^ 2) := decay_sq_summable.mul_left _
  have hSum := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hSq hMajorant
  refine ⟨hSum, (hSum.tsum_le_tsum hSq hMajorant).trans_eq ?_⟩
  rw [tsum_mul_left, squareFactor, mul_comm]

end QG.Scalar.Measurements.Laboratory
