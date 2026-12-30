import QG.Scalar.Dynamics.Einstein.MarkedWords.EndpointColumn
import QG.Scalar.Dynamics.Einstein.MarkedWords.ShellFamily

/-! `sp:II:letters`. Use the actual length as a parameter, independently of the scale d of
the retained row. Only polynomial lengths are needed on large rows. -/

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

/-- The inverse length is in the unit interval. Using this parameter
in the shell theorem at scale one keeps the ordinary dyads comparable. -/
def UniformShell (c : Constants) (U : ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  ShiftShellMotion c (fun _ s => U s⁻¹)

/-- Total energy and clipped square, in the physical scale d. -/
def CappedMotion (c : Constants) (U : ProbeFamily) : Prop :=
  ∀ K ≥ (1:ℝ), ∃ D ≥ K, ∀ N ≥ (0:ℝ), ∀ᶠ d : ℝ in atTop, ∀ a : ProbePoint,
    ∀ v, ShiftCap c (K*d) v → SquareCap c (K*d^(17/20:ℝ)) v →
      ∃ z, ShiftCap c (D*d) z ∧ SquareCap c (D*d^(17/20:ℝ)) z ∧
        ‖z‖ ≤ ‖v‖ ∧ ‖U a v-z‖ ≤ d^(-N)*‖v‖

/-- The two maps agree rapidly on either propagated shell. -/
def ShellComparison (c : Constants) (U V : ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  ∀ {C C₀ θ p N : ℝ}, 1 ≤ C → 1 ≤ C₀ → 0 < θ → θ < 1/10000 → 0 ≤ p → 0 ≤ N →
    ∀ᶠ d : ℝ in atTop, ∀ L ≥ (1:ℝ), L ≤ d^p →
      ∀ v, ShiftShellColumn c C C₀ d 0 θ v → ‖U L v - V L v‖ ≤ d^(-N)*‖v‖

namespace ShiftRows

/-- Both the radial comparison and removal of the occupied carrier
are applied to the retained part before the inverse placement. -/
def Near {c : Constants} (R : ShiftRows c) (U V : ProbeFamily) : Prop :=
  ∀ p ≥ (0:ℝ), ∀ N ≥ (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ a : ProbePoint, a.L ≤ (r j)^p →
    ∀ K v, R.Retained K v → (∀ i, R.col v i ≠ 0 → r j ≤ (2:ℝ)^i.2.2) →
      ‖U a v - V a v‖ ≤ (r j)^(-N)*‖v‖

end ShiftRows

end QG.Scalar.Dynamics.Radiation
