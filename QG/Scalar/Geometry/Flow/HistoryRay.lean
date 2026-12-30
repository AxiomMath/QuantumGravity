import QG.Scalar.Geometry.Flow.AmplitudeCore
import QG.Scalar.Geometry.Flow.CurveLimit

/-! Analytic control propagated across a finite sequence of fixed
additions and signed waits. All statements concern the same actual
perturbed initial curve. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Geometry
open ScalarModel Canonical.BH.RegularFlow Dirichlet

def ControlledRay (x : ℝ → Amp) : Prop :=
  ∃ ρ > 0, ∃ L ≥ 0, ∃ M : ℕ → ℝ,
    (∀ h : ℝ, |h| ≤ ρ → SmoothEnergy (x h) ∧ ∀ m, xNorm m (x h) ≤ M m) ∧
    (∀ h : ℝ, |h| ≤ ρ → normAmp (x h - x 0) ≤ L * |h|) ∧
    ∀ a b : ℝ, a ≠ 0 → |a| ≤ ρ → b ≠ 0 → |b| ≤ ρ →
      normAmp (variationQuotient a (x a) (x 0) - variationQuotient b (x b) (x 0)) ≤
        L * (Real.sqrt |a| + Real.sqrt |b|)

structure RayDerivative (c : Constants) (x : ℝ → Amp) (w : Amp) : Prop where
  control : ControlledRay x
  core : AmpCore c w
  strong : ∀ m, HasDerivAt (fun h => coordinates m (x h)) (coordinates m w) 0
  physical : L2Limit (𝓝[≠] (0 : ℝ)) (fun h => toAmp c (variationQuotient h (x h) (x 0))) (toAmp c w)

end QG.Scalar.Geometry
