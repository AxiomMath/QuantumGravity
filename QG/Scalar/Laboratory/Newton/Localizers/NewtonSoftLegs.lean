import QG.Scalar.Fields.Occupation.ScalarConversionFock

/-! Support below the physical conversion floor, including all spectators. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Boson.Removal

set_option autoImplicit false

/-- Every active leg is below the original B^(-1/8) conversion floor. -/
def NewtonSoftModes (c : Constants) (B : ℝ) {d : ℕ} (u : Lp ℂ 2 (dm d)) : Prop :=
  ∀ᵐ p ∂dm d, u p ≠ 0 → ∀ i, frequency c (p.1 i) < B^(-(1/8):ℝ)

/-- Both orientations of a mode transfer annihilate soft inputs. -/
def NewtonSoftTransfer (c : Constants) (B : ℝ) {d e : ℕ}
    (T : Lp ℂ 2 (dm d) →L[ℂ] Lp ℂ 2 (dm e)) : Prop :=
  (∀ u, NewtonSoftModes c B u → T u = 0) ∧
    (∀ v, NewtonSoftModes c B v → T.adjoint v = 0)

/-- The soft subspace in the uncut physical Fock coordinates. -/
def NewtonSoftLegs {H : Hilbert} (c : Constants) (B : ℝ) (S : Sectors H) (v : H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 → ∀ i, frequency c (k i) < B^(-(1/8):ℝ)

end QG.Scalar.Laboratory
