import QG.Scalar.Dynamics.Einstein.MovingFrames.LowSmall

/-! `sp:II:small-columns`. At strengths whose reciprocal is subpower, any fixed power of
decay suffices on the incident bottom band. The approximating phase is independent of the
incident vector. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

def ResponseBroadPhase {c : Constants} {x : Realized c} (w : Field x)
    (e : Canonical.Background x) (s : TestsAtMarks) (L : ℕ → ℝ) : Prop :=
  ∀ b : ℕ → ℝ, SmallSignal L b → subpower atTop L (fun n => (b n)⁻¹) 0 →
    ∃ p : ℕ → ℝ,
      Tendsto (fun n => (p n - b n * deriv (classicalResponsePhase e s) 0) / (b n)^2)
        atTop (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0 / 2)) ∧
      ∀ R : ℕ → ℝ, subpower atTop L R 0 → (∀ᶠ n in atTop, 1 ≤ R n) →
        ∀ᶠ n in atTop, ∀ v : x.H.E, (∀ᵐ q ∂x.F.energy.law v, q ≤ R n) →
          ‖quantumResponse w s (L n) (b n) v - cis (p n) • v‖ ≤
            (L n)^(1/2 : ℝ) / L n * ‖v‖

end QG.Scalar.Fields
