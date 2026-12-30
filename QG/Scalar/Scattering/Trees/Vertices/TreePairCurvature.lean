import QG.Scalar.Scattering.Trees.Vertices.TreeWardPairConservation

/-! Quadratic curvature at the flat metric on two first-order waves. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

def pairConnection (p : Index → ℂ) (H : CTensor) (a i j : Index) : ℂ :=
  (2 : ℂ)⁻¹ * (wardSign a * (p i * H a j + p j * H a i - p a * H i j))

def quadraticConnection (p q : Index → ℂ) (H K : CTensor) (a i j : Index) : ℂ :=
  -∑ b, wardSign a * (H a b * pairConnection q K b i j + K a b * pairConnection p H b i j)

def quadraticRicci (p q : Index → ℂ) (H K : CTensor) : CTensor :=
  Matrix.of fun i j => ∑ a,
    ((p a + q a) * quadraticConnection p q H K a j i -
      (p j + q j) * quadraticConnection p q H K a a i +
      ∑ b, (pairConnection p H a a b * pairConnection q K b j i +
        pairConnection q K a a b * pairConnection p H b j i -
        (pairConnection p H a j b * pairConnection q K b a i +
        pairConnection q K a j b * pairConnection p H b a i)))

/-- Degree-two contracted Bianchi correction with the first mode assigned to
the metric perturbation and the second mode assigned to the Ricci factor. -/
def quadraticBianchiTerm (p q : Index → ℂ) (H K : CTensor) (j : Index) : ℂ :=
  let R := linearRicciSymbol q K
  (∑ a, ∑ b, flatRaise H a b * (q a * R b j - (2 : ℂ)⁻¹ * (p j + q j) * R a b)) +
    ∑ a, ∑ m, wardSign a *
      (pairConnection p H m a a * R m j + pairConnection p H m a j * R a m)

theorem quadraticBianchiTerm_zero (p q : Index → ℂ) (H K : CTensor)
    (hK : linearRicciSymbol q K = 0) (j : Index) : quadraticBianchiTerm p q H K j = 0 := by
  simp [quadraticBianchiTerm, hK]

theorem sum_ward_indices (f : Index → ℂ) : (∑ a, f a) = f 0 + (f 1 + (f 2 + f 3)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem wardSign_indices : wardSign 0 = -1 ∧ wardSign 1 = 1 ∧ wardSign 2 = 1 ∧ wardSign 3 = 1 := by
  simp [wardSign]

end QG.Scalar.Scattering
