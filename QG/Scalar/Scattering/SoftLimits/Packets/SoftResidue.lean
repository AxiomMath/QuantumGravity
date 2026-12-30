import QG.Scalar.Scattering.Trees.Vertices.SoftTreeSection

/-! The coefficient in the stationary three-body row, with the
soft radial inverse removed. The hard tree carries the pair factorial. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

def softResidue (c : Constants) (p y : Shell 2) (l : Space3) (i : Spins 2) (j : Spins 3) : ℂ :=
  match j 2 with
  | .inr _ => 0
  | .inl (u,v) =>
    let T := fun z : Shell 2 => ∑ b, Tsoft (nullVec (z b)) (unitDirection l) u v
    treeEntry c p y i (firstTwo j) / 2 * ((c.vertex / 2 * (T p - T y) : ℝ) : ℂ)

theorem softResidue_formed (c : Constants) (p y : Shell 2) (l : Space3)
    (i : Spins 2) (j : Spins 3) (a : ℝ) :
    softResidue c p y l i j / (‖l‖ : ℂ) =
      ((c.vertex / (2 * ‖l‖) : ℝ) : ℂ) * (treeEntry c p y i (firstTwo j) / 2 *
        (softTrace c a none p l (j 2) - softTrace c a none y l (j 2))) := by
  rcases h : j 2 with ⟨u,v⟩ | s
  · simp only [softResidue,h,softTrace,formation,mul_one,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sum,Complex.ofReal_sub]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · simp [softResidue,h,softTrace]

end QG.Scalar.Scattering
