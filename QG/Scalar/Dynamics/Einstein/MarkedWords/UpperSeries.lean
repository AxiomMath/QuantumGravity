import QG.Scalar.Fields.Probes.Moments.ResponseMomentSynthesis
import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentRow
import QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord

/-! Retained return series with a residual bounded in the first energy graph. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false

/-- The rows form a priced series with bounded overlap. The residual is
controlled in the ordinary first energy graph of the same cut vector. -/
def ResponseReturnSeries {c : Constants} (x : Realized c) (S : Sectors x.H)
    (u : x.H.E) (M : ℝ) : Prop :=
  ∃ N ≥ (0 : ℝ), ∃ (v : ℕ → x.H.E) (A : ℕ → ShellObservable ℝ) (D : ℕ → Set ℝ)
    (price : ℕ → ℝ) (B : ℝ), 0 ≤ B ∧
    (∀ i, MeasurableSet (D i)) ∧
    (∀ (I : Finset ℕ) n (k : Shell n), ∑ i ∈ I, ‖ind (D i) ((A i).value n k)‖^2 ≤ N) ∧
    (∀ i, ((A i).spectral S).P (D i) (v i) = v i) ∧
    (∀ i, 1 ≤ price i) ∧
    Summable (fun i => (price i * ‖v i‖)^2) ∧
    (∀ i, ∃ z y, Graph ((S.fock c.hbar).energy.power (1/2)) (v i) z ∧
      ResponseMomentGraph S 2 (v i) y ∧ ‖z‖ ≤ price i * ‖v i‖ ∧ ‖y‖ ≤ price i * ‖v i‖) ∧
    x.F.energy.graphBound 1 (u - ∑' i, v i) B ∧
    2 * Real.sqrt N * Real.sqrt (∑' i, (price i * ‖v i‖)^2) + B ≤ M

/-- The retained series and its residual control the mixed graph of the exact return. -/
theorem response_retained_upper_mixed {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ C ≥ (1 : ℝ), ∀ {u : x.H.E} {M : ℝ}, ResponseReturnSeries x S u M →
      ResponseCutMixedBound x S (x.J u) (C*M) := by
  let C := 1 + Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / c.hbar)) ^ (2 : ℕ))
  have hC : 1 ≤ C := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro u M hu
  obtain ⟨N, hN, v, A, D, price, B, _, hD, hOverlap, hv, hPrice, hSquare, hRows, hError, hBudget⟩ := hu
  obtain ⟨_, z, y, hz, hy, hSeries⟩ :=
    response_retained_moment_series S A D hD hN hOverlap v hv price hPrice hSquare hRows
  obtain ⟨e, he, heN⟩ := hError
  rw [hF] at he
  obtain ⟨z', y', hz', hy', hN'⟩ := response_raised_moment_add_error S c.quantum hz hy he
  refine ⟨z', y', by simpa only [x.J.symm_apply_apply] using hz',
    by simpa only [x.J.symm_apply_apply] using hy', hN'.trans ?_⟩
  let P := 2 * Real.sqrt N * Real.sqrt (∑' i, (price i * ‖v i‖)^2)
  have hC₀ := zero_le_one.trans hC
  calc
    _ ≤ P + C * B := add_le_add hSeries (mul_le_mul_of_nonneg_left heN hC₀)
    _ ≤ C * (P + B) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left (by dsimp only [P]; positivity) hC) le_rfl
    _ ≤ C * M := mul_le_mul_of_nonneg_left hBudget hC₀

end QG.Scalar.Fields
