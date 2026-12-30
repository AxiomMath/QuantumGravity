import QG.Canonical.BlackHoles.BindingRanges
import QG.Canonical.BlackHoles.BodyPlacement

/-! Radial profiles for Theorem 16. At fixed momentum and internal shape there is one
radial function on a reserve piece. Its multiplicity is in the shapes. -/

noncomputable section
open MeasureTheory

namespace QG.Canonical.EmissionProfile
open ScalarModel ScalarModel.BH ScalarModel.Null BindingRanges

variable {c : Constants} {n : ℕ} {I : Set ℝ}

/-- After eliminating the total momentum the centred space has
dimension 3(n−1). Replace its scale s by ordinary energy D. The
remaining density factors depend only on the shape and count. -/
def halfDensity (c : Constants) (k : Shell n) : ℝ :=
  let ρ := c.length * ∑ i, ‖centred k i‖
  Real.sqrt (BodyPlacement.polygonDensity c (Body.momentum c k) ρ 1 (shape k))

structure Profile (n : ℕ) (I : Set ℝ) where
  piece : Shell n → ℕ
  partition : Measurable piece
  radial : ℕ → Space3 → ℝ → ℂ
  measurable : ∀ j, Measurable (Function.uncurry (radial j))
  support : ∀ j p d, d ∉ I → radial j p d = 0
  unit : ∀ j p, (∫ d, ‖radial j p d‖^2) = 1

/-- The coefficient may vary with the input, total momentum and
oriented shape. The normalized energy profile is fixed before the input. -/
def Profile.reads (P : Profile n I) (x : Realized c) (v : x.H.E) : Prop :=
  ∃ a : Space3 → Shell n → ℂ, Measurable (Function.uncurry a) ∧
    ∀ᵐ k ∂volume,
      let p := Body.momentum c k
      let y := shape k
      (halfDensity c k : ℂ) * x.F.wave n v k (fun _ => sc) =
        P.radial (P.piece y) p (Body.energy c k) * a p y

structure Pair (I : Set ℝ) where
  five : Profile 5 I
  six : Profile 6 I

def Pair.reads (P : Pair I) (x : Realized c) (v : x.H.E) : Prop :=
  P.five.reads x v ∧ P.six.reads x v

end QG.Canonical.EmissionProfile
