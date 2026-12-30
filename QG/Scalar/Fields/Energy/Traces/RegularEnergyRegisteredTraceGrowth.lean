import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-! The translated Hessian prices are fixed polynomials in the paid inputs. -/

noncomputable section

open Filter
open QG.ScalarModel QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (r)

namespace QG.Scalar.Fields

open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_pow from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-- An allocation of two stochastic and `m` deterministic slots has four
probe factors, at most `2 + m` projected factors and at most two coordinate
expansions of the projected stochastic slots. -/
def registeredTracePolynomial (m : ℕ) (count rank radius probes jets : ℝ) : ℝ :=
  (5 : ℝ) ^ (2 + m) * (2 * count) ^ 2 * (1 + rank) ^ 2 *
    (1 + radius) ^ 4 * (1 + probes) ^ (6 + m) * jets

theorem registeredTrace_polynomial_subpower (m : ℕ) {N d M A B : ℕ → ℝ}
    (hN : subpower atTop r N 0) (hd : subpower atTop r d 0) (hM : subpower atTop r M 0)
    (hA : subpower atTop r A 0) (hB : subpower atTop r B 0) :
    subpower atTop r (fun j => registeredTracePolynomial m (N j) (d j) (M j) (A j) (B j)) 0 := by
  unfold registeredTracePolynomial
  apply tubeRatio_subpower_mul _ hB
  apply tubeRatio_subpower_mul _ (tubeRatio_subpower_pow (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hA) _)
  apply tubeRatio_subpower_mul _ (tubeRatio_subpower_pow (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hM) _)
  apply tubeRatio_subpower_mul _ (tubeRatio_subpower_pow (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hd) _)
  exact tubeRatio_subpower_mul (tubeRatio_subpower_const _)
    (tubeRatio_subpower_pow (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) hN) _)

/-- The operator norm prices of the covariance and its first differential
use the same linear shear bound on the deterministic energy ball. -/
theorem registeredTrace_covariance_prices_subpower {S M : ℕ → ℝ}
    (hS : subpower atTop r S 0) (hM : subpower atTop r M 0) :
    subpower atTop r (fun j => (2 * (S j * M j) + (S j * M j) ^ 2) / 4) 0 ∧
    subpower atTop r (fun j => (1 + S j * M j) * S j / 2) 0 := by
  have hU := tubeRatio_subpower_mul hS hM
  simp only [div_eq_mul_inv]
  exact ⟨tubeRatio_subpower_mul (tubeRatio_subpower_add
      (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) hU) (tubeRatio_subpower_pow hU 2))
      (tubeRatio_subpower_const _),
    tubeRatio_subpower_mul (tubeRatio_subpower_mul
      (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hU) hS) (tubeRatio_subpower_const _)⟩

end QG.Scalar.Fields
