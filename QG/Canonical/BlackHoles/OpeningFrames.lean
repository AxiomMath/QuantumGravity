import QG.ScalarModel.BlackHoles.Carrier

/-! The old unitary coefficients agree with polynomials of degree at most ⌊r²⌋ on SO(3).
See `sp:V:orient-map` and `sp:V:admit`. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Carrier
namespace BH
open QG.ScalarModel.BH

namespace IdleLaw
open QG.ScalarModel.BH.IdleLaw

variable {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s}
structure Frames (s : ScalarModel.BH.IdleLaw.Setting) (n m : ℕ) where
  μ : Measure Mat3
  uniform : uniformFrames μ
  χ : Mat3 → ℝ
  central : ∀ g h, spinFrame g → spinFrame h → χ (g*h) = χ (h*g)
  spectrum : (fun g => (χ g : ℂ)) ∈ Driven.degree (Jp s)
  norm : (∫ g, χ g^2 ∂μ) = 1
  rotate : Mat3 → Unitary (Dits n) (Dits n)
  action : ∀ g h, spinFrame g → spinFrame h → rotate (g*h) = (rotate h).trans (rotate g)
  spin : ∀ v w, ∃ p ∈ Driven.degree ⌊r s.1 ^ 2⌋₊,
    ∀ g, spinFrame g → p g = ⟪v, rotate g w⟫_ℂ
  enter : Iso (Dits n) (Dits m)

def oriented {n m : ℕ} (L : Frames s n m) (g h : Mat3) (v : (Dits n).E) :=
  L.χ (g.transpose*h) • L.enter ((L.rotate g).symm v)

end IdleLaw

end BH

end Carrier

end QG.Canonical
