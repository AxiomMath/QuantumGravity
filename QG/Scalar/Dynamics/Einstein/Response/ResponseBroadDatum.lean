import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadPhase

/-! An approximation along a single sequence of signed strengths.
The spare factor of four permits reading the phase from the vacuum. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

def responseObservedPhase {c : Constants} {x : Realized c} (w : Field x)
    (s : TestsAtMarks) (L b : ℝ) : ℝ :=
  (⟪x.o, quantumResponse w s L b x.o⟫_ℂ).arg

def ResponseBroadDatum {c : Constants} {x : Realized c} (w : Field x)
    (e : Canonical.Background x) (s : TestsAtMarks) (L b : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℝ,
    Tendsto (fun n => (p n - b n * deriv (classicalResponsePhase e s) 0) / (b n)^2)
      atTop (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0 / 2)) ∧
    ∀ R : ℕ → ℝ, subpower atTop L R 0 → (∀ᶠ n in atTop, 1 ≤ R n) →
      ∀ᶠ n in atTop, ∀ v : x.H.E, (∀ᵐ q ∂x.F.energy.law v, q ≤ R n) →
        ‖quantumResponse w s (L n) (b n) v - cis (p n) • v‖ ≤
          ((L n)^(1/2 : ℝ) / L n / 4) * ‖v‖

end QG.Scalar.Fields
