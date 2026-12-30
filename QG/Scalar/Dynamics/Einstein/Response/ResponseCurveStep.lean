import QG.Scalar.Dynamics.Einstein.Response.ResponseCurve
import QG.Scalar.Dynamics.Einstein.Rotations.RotationCuts

/-! A signed step between two curves, with a particle bound uniform
in the moving base strength. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields

set_option autoImplicit false

def ResponseCurveStep {c : Constants} (w : Realized c) (A : Shear c) (S : Sectors w.H)
    (U : Unitary w.H w.H) (L r : ℕ → ℝ) (x : ℕ → ℝ → Amp) (z : Label) (T : ℝ)
    (y : ℕ → ℝ → Amp) : Prop :=
  ∃ K ≥ (0:ℝ), ∀ b : ℕ → ℝ, (∀ᶠ n in atTop, |b n| ≤ r n) →
    ∃ p : ℕ → ℝ → Amp,
      ScaleLabelJet L (fun n t => toAmp c (p n t)) ∧
      (∀ j, Tendsto (fun n => xNorm j (p n 0)) atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop, xNorm 2 (p n 0) ≤ K * |b n|) ∧
      ResponseInnerCut w A S U L b (fun n t =>
        toEnergy c (x n (b n+t)) + energyData c ((b n+t) • z)) p ∧
      ResponseInnerCut w A S U L b (fun n t => toEnergy c (y n (b n+t)))
        (fun n t => freeFlight T (p n t))

end QG.Scalar.Dynamics.Einstein
