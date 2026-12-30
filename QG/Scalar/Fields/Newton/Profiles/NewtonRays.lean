import QG.Scalar.Fields.Newton.Cubic.NewtonRaysEntrance
import QG.Scalar.Fields.Newton.Profiles.NewtonTerminal

/-! Seven terminal RMS estimates on the same signed launch and background. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Geometry (ShortSignedEntrance)

variable {c : Constants} {x : Realized c}

/-- Shrink the two positive parameters together, then fix the tolerance
before the real scale. Only the seven specified trials enter the comparison. -/
theorem newton_rays_of_comparison {F : Factors x} (hF : Assigned x F)
    (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {T : History → Tangent} (hT : Canonical.Linearizes e T)
    (p q f : Test) (E : TT) {δ : ℝ} (hδ : δ ∈ Ioo 0 e.small)
    (hFit : ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      0 < y.1 → 0 < y.2 → ∀ z h, NewtonTrial p q f E z h →
        ShortSignedEntrance e T (y.1 • z) δ y.2 →
        NewtonOneWaitComparison w e S (y.1 • z) h y.2) :
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      ∀ z h, NewtonTrial p q f E z h → ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
        rms (w.Φ (responseProbe L (amplitude c.hbar h)))
          (x.wait (L*y.2) (launch w (y.1 • z) L))
          (ell c (amplitude c.hbar h) (e.flow (energyData c (y.1 • z)) y.2)) ε := by
  filter_upwards [newton_rays_entrance e hT p q f E hδ, hFit] with y hy hfit z h hz
  exact newton_terminal_rms hF ho w e A S B hx hz.commuting
    (hfit hy.1 hy.2.1 z h hz (hy.2.2 _ _ hz))

end QG.Scalar.Fields
