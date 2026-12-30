import QG.Scalar.Scattering.PairComparison.PairClockCorrection

/-! The lower antecedent of the separate continuum uses only the
original bands. Both total entries use the same skew carrier. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialForms

def pairClockSplice {c : Constants} {x : Realized c}
    (p : Packets x) (A : CollisionData) (ϑ : LogMass.Cutoff) (d : ActiveBands.Data)
    (B : ℝ) (T : Op x.H) (N : ℕ) (u v : x.H.E) (z : ℂ) : Prop :=
  let L := LowerClock.low x B
  let D := L * T * L
  let P := LowerClock.cut x B N
  ∃ all inside original, totalEntry x D u v all ∧ totalEntry x D (P u) (P v) inside ∧
    (∀ b, LowerClock.bandDomain p A ϑ d (2*b+1) N (P u) (P v)) ∧
    HasSum (fun b => LowerClock.band p A ϑ d (2*b+1) N (P u) (P v)) original ∧
    z = all + (original - inside)

end QG.Scalar.Scattering
