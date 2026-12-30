import QG.Geometry.Hamiltonian.VertexReduction
import QG.Geometry.Hamiltonian.ScalarVertex
import QG.Geometry.Hamiltonian.MixedVertex

/-! The TT longitudinal correction drops out of the cubic integral.
The curvature term keeps its original divergence convention. -/

noncomputable section
open Matrix MeasureTheory
namespace QG.Geometry
open ScalarModel

variable {c : Constants}

def longitudinalPair (C : Chart c) (z : Label) (j : ℕ) (x : Space3) :=
  (tensorAt z.2.1 x * longitudinalAt (rayPot C z j).Y x).trace

theorem integrand_three (C : Chart c) (z : Label) (x : Space3) :
    rayField 3 (energyIntegrand C z) x =
      cubicDensity c (curvCoeff 3) z x + c.kappa * longitudinalPair C z 2 x := by
  rw [integrand_terms, (vertex_shift_coeffs C z x).1 3 (by decide), add_zero,
    (kinetic_coeffs C z x).2.1]
  have hk : c.kappa ^ 3 / c.gamma = 2 * c.kappa := by
    rw [pow_succ, kappa_sq]
    field_simp [(gamma_pos c).ne']
  rw [mul_div_right_comm (c.kappa^3) _ c.gamma, hk]
  unfold cubicDensity longitudinalPair vertexW tensorAt
  ring

theorem cubic_vertex (C : Chart c) (z : Label) :
    Integrable (cubicDensity c (curvCoeff 3) z) ∧
    rayCoeff 3 (fun t : ℝ => C.energy (t • z)) = ∫ x, cubicDensity c (curvCoeff 3) z x := by
  obtain ⟨hi, he⟩ := energy_integrand_coeff C z 3
  have hp : Integrable (longitudinalPair C z 2) := (vertex_pair C z 2).1
  have hz : (∫ x, longitudinalPair C z 2 x) = 0 := (vertex_pair C z 2).2
  have hd : cubicDensity c (curvCoeff 3) z = fun x =>
      rayField 3 (energyIntegrand C z) x - c.kappa * longitudinalPair C z 2 x :=
    funext fun x => by rw [integrand_three, add_sub_cancel_right]
  rw [hd, integral_sub hi (hp.const_mul _), integral_const_mul, hz, mul_zero, sub_zero]
  exact ⟨hi.sub' (hp.const_mul _), he⟩

theorem mixed_vertex (C : Chart c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] Label) (u v w : E) (q : TT) (f g : Test)
    (hu : L u = ((q, 0), (0, 0))) (hv : L v = ((0, f), (0, 0)))
    (hw : L w = ((0, g), (0, 0))) :
    let m (x : Space3) := ∑ i, ∑ j, q.val i j x * partialD f i x * partialD g j x
    Integrable m ∧
      iteratedFDeriv ℝ 3 (fun y => C.energy (L y)) 0 ![u, v, w] = -c.kappa * ∫ x, m x :=
  mixed_vertex_of_cubic C (cubic_vertex C) L u v w q f g hu hv hw

end QG.Geometry
