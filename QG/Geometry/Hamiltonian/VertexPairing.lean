import QG.Geometry.Hamiltonian.VertexFields
import QG.Geometry.Hamiltonian.FlatKinetic
import QG.Geometry.Constraints.Kernel

/-! Dirichlet and longitudinal integral identities for the ray coefficients. -/

noncomputable section
open Matrix MeasureTheory
namespace QG.Geometry
open ScalarModel

variable {c : Constants}

private theorem grad2_scaled (r : ℝ) (u : Function3) (x : Space3) :
    grad2 (fun y => r * u y) x = r * grad2 u x := by
  simp only [grad2, partialD_scale, Finset.mul_sum]

theorem vertex_dirichlet (C : Chart c) (z : Label) (hi : Integrable (quadraticSource z))
    (he : ∀ x, -grad2 (vertexU C z) x = quadraticSource z x) :
    let u := (rayPot C z 2).u
    Integrable (gradientSquare u) ∧ Integrable (fun x => vertexU C z x * quadraticSource z x) ∧
      (∫ x, gradientSquare u x) = c.kappa^4 * ∫ x, vertexU C z x * quadraticSource z x := by
  intro u
  have hu : EndField u := (rayPot_end C z 2).scalar
  have hgrad : Integrable (gradientSquare u) := hu.gradient_decay.integrable (by decide)
  obtain ⟨F, hF⟩ := hu.field.rep
  have hProd : Integrable (fun x => vertexU C z x * quadraticSource z x) := by
    have hb := integrable_bounded hi (weightBCF 3 * F)
    have hp : (fun x => vertexU C z x * quadraticSource z x) =
        fun x => (c.kappa^2)⁻¹ * (quadraticSource z x * (weightBCF 3 * F) x) := by
      funext x
      change u x / c.kappa^2 * quadraticSource z x =
        (c.kappa^2)⁻¹ * (quadraticSource z x * (weight 3 x * F x))
      rw [hF x]
      ring
    rw [hp]
    exact hb.const_mul _
  have hnorm : u = fun x => c.kappa^2 * vertexU C z x := by
    funext x
    change u x = c.kappa^2 * (u x / c.kappa^2)
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 (kappa_pos c).ne')]
  have hlap (x : Space3) : grad2 u x = -(c.kappa^2 * quadraticSource z x) := by
    calc
      _ = grad2 (fun y => c.kappa^2 * vertexU C z y) x := congrArg (fun u => grad2 u x) hnorm
      _ = c.kappa^2 * grad2 (vertexU C z) x := grad2_scaled _ _ _
      _ = _ := by rw [← he x, mul_neg, neg_neg]
  have hdiv : divergence (dirichletFlux u) =
      fun x => gradientSquare u x - c.kappa^4 * (vertexU C z x * quadraticSource z x) := by
    funext x
    rw [hu.dirichlet, hlap, congrFun hnorm x]
    ring
  have hscaled : Integrable (fun x => c.kappa^4 * (vertexU C z x * quadraticSource z x)) :=
    hProd.const_mul _
  have hInt : Integrable (divergence (dirichletFlux u)) := by
    rw [hdiv]
    exact hgrad.sub' hscaled
  have hFlux (i : Axis) : Falls 10 (dirichletFlux u i) :=
    Falls.mul (d := 3) (e := 7) (f := u) (g := partialD u i) hu.field (hu.gradient i)
  have hz := divergence_zero (v := dirichletFlux u) hu.dirichlet_smooth hFlux hInt
  rw [hdiv, integral_sub hgrad hscaled, integral_const_mul] at hz
  exact ⟨hgrad, hProd, sub_eq_zero.mp hz⟩

theorem vertex_pair (C : Chart c) (z : Label) (j : ℕ) :
    let f := fun x => (tensorAt z.2.1 x * longitudinalAt (rayPot C z j).Y x).trace
    Integrable f ∧ (∫ x, f x) = 0 := by
  intro f
  let Y := (rayPot C z j).Y
  have he : f = fun x => ∑ i, ∑ k, z.2.1.val i k x * longitudinal Y i k x := by
    funext x
    change (tensorAt z.2.1 x * longitudinalAt Y x).trace = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorAt, longitudinalAt, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [longitudinal, kr, eq_comm (a := k) (b := i)]
    ring
  rw [he]
  exact tt_longitudinal_pair z.2.1 (rayPot_end C z j).vector

end QG.Geometry
