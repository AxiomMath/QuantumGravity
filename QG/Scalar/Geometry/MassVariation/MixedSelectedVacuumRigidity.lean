import QG.Scalar.Geometry.MassVariation.MixedSelectedContinuity
import QG.Scalar.Geometry.Normalization.VacuumSourceCancellation

/-! Apply scalar vacuum rigidity on the actual mixed selected chart. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

/-- The selected primal slots converge uniformly in space, with ordered
spatial derivatives through order three, along each normalized smooth
mixed affine ray. -/
theorem onBranch_mixed_primal_uniform
    {y w : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    :
    ∀ (k : Option Axis) (l : List Axis), l.length ≤ 3 → ∀ ε > (0 : ℝ),
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
        ‖spatialDerivative (auxiliarySlot (solve (y+s • w)) (false,k)) l x -
          spatialDerivative (auxiliarySlot a (false,k)) l x‖ < ε :=
  onBranch_mixed_primal_uniform_of_scalar_rigidity
    (fun _ hh hn hEnd hD he => conformal_eq_one_of_nonnegative_vacuum_polynomial hh hn he hEnd hD)
    hbranch hd hy hw hn

/-- The actual continuation supplies the mixed stationary germ along
each normalized smooth affine ray through the entrance. -/
theorem continuation_selected_mixed_entrance
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (hn : xNorm 6 w ≤ 1) {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (hbranch : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    :
    ∃ U : ℝ → AuxiliarySlot → ScalarCompletion 6, ContDiffAt ℝ 4 U 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), ∀ q x,
        dirichletValue 4 (U s q) x = auxiliarySlot (A.solve t (A.y t+s • w)) q x) ∧
      ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot,
        ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => auxiliarySlot (A.solve t (A.y t+p.1 • w)) q p.2)
          (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) :=
  continuation_selected_mixed_entrance_of_scalar_rigidity
    (fun _ hh hn hEnd hD he => conformal_eq_one_of_nonnegative_vacuum_polynomial hh hn he hEnd hD)
    A t w hw hn hd hbranch

end QG.Scalar.Geometry.Dirichlet
