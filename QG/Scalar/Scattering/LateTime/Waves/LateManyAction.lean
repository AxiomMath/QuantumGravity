import QG.Scalar.Scattering.LateTime.Waves.LateManyWave

/-! Quantitative transport of positive split phases. A smaller
input energy cap may be chosen for each output cap. For a fixed
error precision the size cost precedes the requested gain in
variation. In a product these two choices run in opposite orders. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

/-- At a date |t| = s⁻ᴴ the gain in the Lipschitz bound is measured
relative to |t|. All powers precede the value of s and the input. -/
def LateManyAction {c : Constants} (x : Realized c) (N M : ℕ) (T : Op x.H) : Prop :=
  ∀ F > (0 : ℝ), ∃ E > (0 : ℝ), ∀ p k : ℕ, ∃ q : ℕ, ∀ b : ℕ, ∃ l : ℕ,
    ∀ H ≥ l, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t : ℝ, |t| = (s^H)⁻¹ →
      ∀ u : x.H.E, LateManyWave x N t E (s^p)⁻¹ (|t| * s^l) u →
        ∃ v, ‖T u - v‖ ≤ s^k ∧ LateManyWave x M t F (s^q)⁻¹ (|t| * s^b) v

end QG.Scalar.Scattering
