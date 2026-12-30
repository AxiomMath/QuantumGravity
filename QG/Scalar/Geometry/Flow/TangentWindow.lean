import QG.Scalar.Geometry.Flow.TangentRestart
import QG.Scalar.Geometry.Flow.TangentBounds

/-! A common entrance size for all homogeneous variational equations
and continuity of the propagator on compact parameter sets. -/

noncomputable section
open Set
namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical.BH.RegularFlow

structure TangentWindow {c : Constants} (F : EinsteinFlow c) (d K : ℝ) : Prop where
  positive : 0 < d
  small : d ≤ F.size
  bound : 1 ≤ K
  interval : ∀ {δ : ℝ} {x : Amp}, δ ∈ Ioc 0 d → SmoothEnergy x → xNorm 6 x ≤ δ →
    F.TangentInterval K x (F.time / δ)
  continuous : ∀ {P : Type} [TopologicalSpace P] {S : Set P} {x v : P → Amp} {t : P → ℝ}
    {δ : ℝ}, δ ∈ Ioc 0 d → IsCompact S →
    (∀ p ∈ S, SmoothEnergy (x p) ∧ SmoothEnergy (v p) ∧ xNorm 6 (x p) ≤ δ ∧ |t p| ≤ F.time / δ) →
    (∀ m, ContinuousOn (coordinates m ∘ x) S) → (∀ m, ContinuousOn (coordinates m ∘ v) S) →
    ContinuousOn t S → ∀ m, ContinuousOn (fun p => coordinates m (F.tangent (x p) (v p) (t p))) S

end QG.Scalar.Geometry.EinsteinFlow
