import QG.Scalar.Scattering.LateTime.Waves.LatePhaseWave
import QG.Scalar.Scattering.Collision.Generators.FullDatedEnds

/-! At an end of a hard experiment the identity and the change in
the physical marks have different regularity in the date. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {n : ℕ}

def lateArm (M : Ends z) (split : Bool) (j : EndKind n) (t : ℝ) (u : Sector n) : x.H.E :=
  if split then markedEnergyCorrection M j t u else datedEnergyColumn M none t u

/-- Write |t| = σ⁻ᴴ. Both regularity exponents precede the compact
sets. The bound on the identity column is independent of σ. On a
split the variation is smaller than the date by a factor σ¹⁷. -/
def LateArmControl (M : Ends z) (n d : ℕ) (split : Bool) : Prop :=
  ∃ N h : ℕ, ∀ H ≥ h, ∀ {P : Set (Shell n)} {F : Set (Sector n)},
    IsCompact P → SmoothPackets c F P → ∀ {δ : ℝ}, 0 < δ →
    (∀ q ∈ P, ∀ i, δ ≤ ‖q i‖) →
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ j : EndKind n,
      ∀ {σ t : ℝ}, σ ∈ Ioc (0 : ℝ) (a^H) → |t| = (σ^H)⁻¹ →
        let v := lateArm M split j t (rescalePacket a u)
        ‖v‖ ≤ C ∧ ∃ y, ‖v-y‖ ≤ C*a^d ∧
          LatePhaseWave x N split t (if split then σ⁻¹ else (a^H)⁻¹)
            (if split then (σ^(H-17))⁻¹ else (a^H)⁻¹) y

end QG.Scalar.Scattering
