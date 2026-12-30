import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! A joint comparison of the comoving graph at every order and the
low-band Hilbert norm with one phase on the whole incident ball. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false

variable {c : Constants}

/-- The reference is expressed in comoving coordinates. The first term
in the error pays the translated quadratic and the second the residual
cubic and the two physical cutoffs. -/
structure PowerComparison (x : Realized c) (L b : ℕ → ℝ)
    (U V : ℕ → Unitary x.H x.H) : Prop where
  graph : PulseTransport x L U
  price : ∃ γ : ℕ → ℝ, ∀ ξ : ℝ, 0 < ξ → ∃ k : ℕ, 1 ≤ k ∧
    ∀ᶠ n in atTop, ∀ {R : ℝ}, 1 ≤ R → R ≤ (L n)^(1/100 : ℝ) →
      ∀ {v : x.H.E} {D : ℝ}, ‖v‖ ≤ D → x.F.energy.graphBound k v (D*R^k) →
        ‖U n v - cis (γ n) • V n v‖ ≤ (L n)^ξ * (|b n| * R + (L n)⁻¹) * D

/-- Input and output labels are both given before dilation. -/
def PowerTransfer (x : Realized c) (S : Sectors x.H) (L b : ℕ → ℝ)
    (a g : ℕ → Amp) (U V : ℕ → Unitary x.H x.H) : Prop :=
  PowerComparison x L b (fun n => ((pulseLabFrame x S (L n) (a n)).trans (U n)).trans
    (pulseLabFrame x S (L n) (g n)).symm) V

end QG.Scalar.Dynamics.Radiation
