import QG.Scalar.Scattering.Collision.Generators.FullDatedHard

/-! The two estimates in Volume II, `sp:II:late`. Use separate constants for the identity
comparison and the change on replacing either mark. Both powers are chosen before the
compact supports. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w}

def LateIdentity (M : Ends z) (r s b : ℕ) (H : ℝ) : Prop :=
  ∀ {P : Set (Shell r)} {Q : Set (Shell s)}, Hard P Q →
    ∀ {F : Set (Sector r)} {G : Set (Sector s)}, SmoothPackets c F P → SmoothPackets c G Q →
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t : Dates, a^(-H) ≤ t.length →
      ∀ u ∈ F, ∀ v ∈ G,
        ‖tested M none none (rescalePacket a u) (rescalePacket a v) (some t) -
          tested M none none (rescalePacket a u) (rescalePacket a v) none‖ ≤
          C * a^(r+s) * (1+|Real.log a|)^b

def LateMarkedChange (M : Ends z) (r s b : ℕ) (H : ℝ) : Prop :=
  ∀ {P : Set (Shell r)} {Q : Set (Shell s)}, Hard P Q →
    ∀ {F : Set (Sector r)} {G : Set (Sector s)}, SmoothPackets c F P → SmoothPackets c G Q →
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t : Dates, a^(-H) ≤ t.length →
      ∀ u ∈ F, ∀ v ∈ G, ∀ i j,
        ‖tested M i j (rescalePacket a u) (rescalePacket a v) (some t) -
          tested M none none (rescalePacket a u) (rescalePacket a v) (some t)‖ ≤
          C * a^(r+s) * (1+|Real.log a|)^b

end QG.Scalar.Scattering
