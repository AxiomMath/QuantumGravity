import QG.Canonical.Scattering

/-! The unmarked part of the five-leg amplitude, at arbitrary independent
dates. It also supplies the stationary readings of all marked packets. -/

noncomputable section
open Filter
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w}

def FastFiveDirect (m : Ends z) : Prop :=
  ∀ U : Set (Shell 2), ∀ V : Set (Shell 3), Hard U V →
    ∀ F G, SmoothPackets c F U → SmoothPackets c G V →
    (∀ u ∈ F, Canonical.ScalarPair u) → (∀ v ∈ G, Canonical.TensorTriple v) →
    ∀ a t, fastDates a t → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ u ∈ F, ∀ v ∈ G,
      hardError m none none u v (a n) (some (t n)) < ε * a n ^ 3 ∧
      hardError m none none v u (a n) (some (t n)) < ε * a n ^ 3

end QG.Scalar.Scattering
