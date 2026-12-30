import QG.Scalar.Scattering.PhaseSpace.ScreenGauge
import QG.Scalar.Scattering.Trees.Vertices.WardStationaryStep
import QG.Scalar.Scattering.Trees.Vertices.TreeWardMomentum

/-! Unit-mass hypotheses for uniform hard five-leg estimates.
A nonzero tensor has negative signed time. The only two scalar legs
together carry the entire incoming momentum. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Set

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure FastFiveInputs (δ : ℝ) (k : ι → Four) (u : ι → Mode) : Prop where
  total : ∑ a, k a = 0
  null : ∀ a, minkowski (k a) (k a) = 0
  energy : ∀ a, |(k a).1| ∈ Icc δ 1
  screen : ∀ a, CovariantScreen (k a) (u a).1
  time : ∀ a i, (u a).1 0 i = 0
  metric : ∀ a i j, ‖(u a).1 i j‖ ≤ 6
  scalar : ∀ a, ‖(u a).2‖ ≤ 6
  past : ∀ a, (u a).1 ≠ 0 → (k a).1 ≤ -δ
  product : ∀ a b, a ≠ b → ‖(u a).2 * (u b).2‖ ≤ |squareMass k {a,b}|
  derivative : ∀ A i, ‖derivativeMultiplier k A i‖ ≤ 6

namespace FastFiveInputs
variable {δ : ℝ} {k : ι → Four} {u : ι → Mode} (h : FastFiveInputs δ k u)

include h

theorem free (c : Constants) (a : ι) : wardEuler c k (jetSeed u) {a} = 0 :=
  seedEuler_null c k u a (h.null a) (h.screen a).1 (h.screen a).2.1 (h.screen a).2.2

theorem divergence (a : ι) (i : Index) : flatDivergence (derivativeMultiplier k {a}) (u a).1 i = 0 := by
  rw [flatDivergence_multiplier_singleton, (h.screen a).2.2, mul_zero]

end FastFiveInputs

end QG.Scalar.Scattering
