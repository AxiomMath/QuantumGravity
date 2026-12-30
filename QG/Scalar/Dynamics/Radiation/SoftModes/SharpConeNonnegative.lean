import QG.Scalar.Dynamics.Radiation.Counting.ConeFields
import QG.Geometry.Constraints.SpinIdentity

/-! Positivity of the first-edge density implies the Pauli cone bound. -/

noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Testing all sufficiently small constant spinors is enough, since the
Pauli quadratic form is homogeneous of degree two. -/
theorem cone_nonnegative {c : Constants} (A : ConeFrame c) {E : ℝ} {P : Space3} {q : FieldInput}
    (h : ∀ᶠ u : Spinor in 𝓝 0, ∃ w : ConeSpin,
      (∀ᵐ x ∂volume, pauliSum (A.U ((q,u),w) x) = 0) ∧
      (∫ x, A.density ((q,u),w) x) = c.gamma / 4 * (E * (u ⬝ᵥ u) -
        ∑ i, P i * spinPair u (pauli i) u)) :
    ‖P‖ ≤ E := by
  apply pauli_cone
  intro v
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h
  let a := δ / (2 * (‖v‖ + 1))
  have hden : 0 < 2 * (‖v‖ + 1) := by positivity
  have ha : 0 < a := div_pos hδ hden
  have hsmall : a • v ∈ Metric.ball (0 : Spinor) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    calc
      a * ‖v‖ < a * (2 * (‖v‖ + 1)) :=
        mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) ha
      _ = δ := div_mul_cancel₀ _ hden.ne'
  obtain ⟨w, hDirac, hIntegral⟩ := hball hsmall
  have hpos : 0 ≤ ∫ x, A.density ((q, a • v), w) x := by
    apply integral_nonneg_of_ae
    filter_upwards [hDirac] with x hx
    rw [ConeFrame.density, spinSquare, hx, zero_dotProduct, sub_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg
      (Finset.sum_nonneg fun _ _ => spin_self_nonneg _)
      (mul_nonneg (div_nonneg (gamma_pos c).le (by norm_num)) (spin_self_nonneg _)))
  rw [hIntegral] at hpos
  have hquad := nonneg_of_mul_nonneg_right hpos (div_pos (gamma_pos c) (by norm_num))
  have hdot : (a • v) ⬝ᵥ (a • v) = a ^ 2 * (v ⬝ᵥ v) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hspin (i : Axis) : P i * spinPair (a • v) (pauli i) (a • v) =
      a ^ 2 * (P i * spinPair v (pauli i) v) := by
    simp only [spinPair, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  simp_rw [hdot, hspin, ← Finset.mul_sum] at hquad
  have hfactor : E * (a ^ 2 * (v ⬝ᵥ v)) - a ^ 2 * ∑ i, P i * spinPair v (pauli i) v =
      a ^ 2 * (E * (v ⬝ᵥ v) - ∑ i, P i * spinPair v (pauli i) v) := by ring
  rw [hfactor] at hquad
  exact nonneg_of_mul_nonneg_right hquad (sq_pos_of_pos ha)

end QG.Scalar.Dynamics.Radiation
