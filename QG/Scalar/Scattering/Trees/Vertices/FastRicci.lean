import QG.Scalar.Scattering.Trees.Vertices.TreePairCurvature
import QG.Scalar.Scattering.Trees.Vertices.TreeWardLinearSymbol

/-! Transverse trace-free contractions of the quadratic Ricci symbol. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

/-- The ordered contribution with the first tensor in the inverse metric
and the first connection in the connection product. -/
def fastRicciTerm (p q : Index → ℂ) (H K : CTensor) (i j : Index) : ℂ :=
  let D := flatDivergence q H
  let F := flatDivergence p K
  let A (i : Index) := ∑ b, wardSign b * D b * K b i
  let T := ∑ a, ∑ b, wardSign a * wardSign b * H a b * K b a
  let U (i j : Index) := ∑ a, wardSign a * H a j * K a i
  show ℂ from
    -(2 : ℂ)⁻¹ * (q j * A i + q i * A j - wardDot D q * K j i) -
      (4 : ℂ)⁻¹ * (p j * q i * T + 2 * D j * F i - 2 * wardDot p q * U i j)

private theorem pairConnection_trace_zero (p : Index → ℂ) (H : CTensor)
    (ht : flatTrace H = 0) (b : Index) :
    (∑ a, pairConnection p H a a b) = 0 := by
  have he (a : Index) : pairConnection p H a a b =
      ((2 : ℂ)⁻¹ * p b) * (wardSign a * H a a) := by
    unfold pairConnection
    ring
  simp only [he, ← Finset.mul_sum]
  change ((2 : ℂ)⁻¹ * p b) * flatTrace H = 0
  rw [ht, mul_zero]

private theorem pairConnection_trace_product (p q : Index → ℂ) (H K : CTensor)
    (ht : flatTrace H = 0) (i j : Index) :
    (∑ a, ∑ b, pairConnection p H a a b * pairConnection q K b j i) = 0 := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, pairConnection_trace_zero p H ht, zero_mul, Finset.sum_const_zero]

private theorem pairConnection_derivative (p q : Index → ℂ) (H K : CTensor)
    (hp : ∀ b, flatDivergence p H b = 0) (i j : Index) :
    (∑ a, ∑ b, (p a + q a) * (wardSign a * (H a b * pairConnection q K b j i))) =
      (2 : ℂ)⁻¹ * (q j * (∑ b, wardSign b * flatDivergence q H b * K b i) +
        q i * (∑ b, wardSign b * flatDivergence q H b * K b j) -
        wardDot (flatDivergence q H) q * K j i) := by
  let D := flatDivergence q H
  calc
    _ = ∑ b, (flatDivergence p H b + D b) * pairConnection q K b j i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [D, flatDivergence, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = (2 : ℂ)⁻¹ * ∑ b, (q j * (wardSign b * D b * K b i) +
        q i * (wardSign b * D b * K b j) - (wardSign b * D b * q b) * K j i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hp b, zero_add, pairConnection]
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, D, wardDot]

private theorem ward_double_sum_swap (L : Index → Index → ℂ) :
    (∑ a, ∑ b, wardSign a * wardSign b * L b a) =
      ∑ a, ∑ b, wardSign a * wardSign b * L a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [mul_comm (wardSign b) (wardSign a)]

private theorem pairConnection_product (p q : Index → ℂ) (H K : CTensor)
    (hH : ∀ i j, H i j = H j i) (hK : ∀ i j, K i j = K j i) (i j : Index) :
    (∑ a, ∑ b, pairConnection p H a j b * pairConnection q K b a i) =
      (4 : ℂ)⁻¹ * (p j * q i * (∑ a, ∑ b, wardSign a * wardSign b * H a b * K b a) +
        2 * flatDivergence q H j * flatDivergence p K i -
        2 * wardDot p q * (∑ a, wardSign a * H a j * K a i)) := by
  let traceTerm (a b : Index) := p j * q i * H a b * K b a
  let crossTerm (a b : Index) := (q a * H a j) * (p b * K b i)
  let dotTerm (a b : Index) := (p b * q b) * (H a j * K a i)
  let first (a b : Index) := p j * q a * H a b * K b i
  let second (a b : Index) := p b * q i * H a j * K b a
  have htrace : (∑ a, ∑ b, wardSign a * wardSign b * traceTerm a b) =
      p j * q i * (∑ a, ∑ b, wardSign a * wardSign b * H a b * K b a) := by
    simp only [traceTerm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hcross : (∑ a, ∑ b, wardSign a * wardSign b * crossTerm a b) =
      flatDivergence q H j * flatDivergence p K i := by
    unfold flatDivergence
    rw [Finset.sum_mul]
    simp only [crossTerm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hdot : (∑ a, ∑ b, wardSign a * wardSign b * dotTerm a b) =
      wardDot p q * (∑ a, wardSign a * H a j * K a i) := by
    rw [mul_comm (wardDot p q)]
    unfold wardDot
    rw [Finset.sum_mul]
    simp only [dotTerm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  calc
    _ = (4 : ℂ)⁻¹ * ∑ a, ∑ b, wardSign a * wardSign b *
        (traceTerm a b + crossTerm a b + crossTerm b a - dotTerm a b - dotTerm b a +
          (first a b - first b a) + (second a b - second b a)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp only [pairConnection, traceTerm, crossTerm, dotTerm, first, second]
      rw [hH b a, hH j b, hK a b]
      ring
    _ = (4 : ℂ)⁻¹ * ((∑ a, ∑ b, wardSign a * wardSign b * traceTerm a b) +
        2 * (∑ a, ∑ b, wardSign a * wardSign b * crossTerm a b) -
        2 * (∑ a, ∑ b, wardSign a * wardSign b * dotTerm a b)) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ward_double_sum_swap crossTerm, ward_double_sum_swap dotTerm,
        ward_double_sum_swap first, ward_double_sum_swap second]
      ring
    _ = _ := by rw [htrace, hcross, hdot]; ring

/-- Both ordered terms and the derivative of the traced connection give
the complete quadratic Ricci coefficient of a TT pair. -/
theorem quadraticRicci_split (p q : Index → ℂ) (H K : CTensor)
    (hH : ∀ i j, H i j = H j i) (hK : ∀ i j, K i j = K j i)
    (htH : flatTrace H = 0) (htK : flatTrace K = 0)
    (hp : ∀ i, flatDivergence p H i = 0) (hq : ∀ i, flatDivergence q K i = 0)
    (i j : Index) :
    quadraticRicci p q H K i j = fastRicciTerm p q H K i j + fastRicciTerm q p K H i j -
      (p j + q j) * ∑ a, quadraticConnection p q H K a a i := by
  have hcomm (a : Index) : q a + p a = p a + q a := add_comm _ _
  have hderiv : (∑ a, (p a + q a) * quadraticConnection p q H K a j i) =
      -(∑ a, ∑ b, (p a + q a) * (wardSign a * (H a b * pairConnection q K b j i))) -
        (∑ a, ∑ b, (q a + p a) * (wardSign a * (K a b * pairConnection p H b j i))) := by
    simp only [quadraticConnection, hcomm, mul_neg, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  simp only [quadraticRicci, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hderiv, pairConnection_derivative p q H K hp, pairConnection_derivative q p K H hq,
    pairConnection_trace_product p q H K htH, pairConnection_trace_product q p K H htK,
    pairConnection_product p q H K hH hK, pairConnection_product q p K H hK hH]
  simp only [fastRicciTerm, ← Finset.mul_sum]
  ring

end QG.Scalar.Scattering
