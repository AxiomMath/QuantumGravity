import QG.Geometry.Hamiltonian.RayMetric
import QG.Geometry.Hamiltonian.SourceRecursion
import QG.Geometry.Hamiltonian.KineticVertex
import QG.Geometry.Hamiltonian.VertexPairing
import QG.Geometry.Hamiltonian.EndApprox

/-! Normalization of the quadratic scalar potential, including the
spatial end estimates and the integrated Dirichlet correction. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

variable {c : Constants}

theorem scalar_source_two (C : Chart c) (z : Label) (x : Space3) :
    rayCoeff 2 (fun t : ℝ => scalarSource c (t • z) (C.solve (t • z)) x) =
      c.kappa ^ 2 * quadraticSource z x := by
  let K (t : ℝ) := kinetic c (t • z) (C.solve (t • z)) x
  let R (t : ℝ) := curvatureRemainder (solvedRayMetric C z t) x
  have hk : AnalyticAt ℝ K 0 := ((plane_bounds C (rayLabel z)).kinetic_profile 0).bound.eval x
  have hr : AnalyticAt ℝ R 0 := (solved_metric_germ C z).remainder.improved.eval x
  change rayCoeff 2 (fun t => c.gamma / 2 * K t - R t / 2) = _
  rw [rayCoeff_sub (f := fun t => c.gamma / 2 * K t) (g := fun t => R t / 2) 2
    (analyticAt_const.mul hk) hr.div_const, rayCoeff_scale, rayCoeff_div,
    (show rayCoeff 2 K = _ from (kinetic_coeffs C z x).1),
    (show rayCoeff 2 R = _ from remainder_two C z x), quadraticSource, kappa_sq]
  ring

theorem Decay.ray_falls {d : ℕ} {f : ℝ → Function3} (h : Decay d f) (j : ℕ) :
    Falls d (rayField j f) := by
  rw [rayField_eq]
  exact (h.falls (fun _ : Fin j => 1)).scale _

theorem quadratic_falls (C : Chart c) (z : Label) : Falls 14 (quadraticSource z) := by
  have h := ((scalar_ray_decay C z).ray_falls 2).scale (c.kappa ^ 2)⁻¹
  convert h using 1
  funext x
  rw [rayField, scalar_source_two, inv_mul_cancel_left₀ (pow_ne_zero 2 (kappa_pos c).ne')]

theorem scalar_vertex (C : Chart c) (z : Label) (x : Space3) :
    -grad2 (vertexU C z) x = quadraticSource z x := by
  have h := ((poisson_coeffs C z 2).1 x).trans (scalar_source_two C z x)
  have he : vertexU C z = fun y => (c.kappa ^ 2)⁻¹ * (rayPot C z 2).u y :=
    funext fun _ => div_eq_inv_mul _ _
  have hd : grad2 (vertexU C z) x = (c.kappa ^ 2)⁻¹ * grad2 (rayPot C z 2).u x := by
    rw [he]
    simp only [grad2, partialD_scale, Finset.mul_sum]
  rw [hd, ← mul_neg, h, inv_mul_cancel_left₀ (pow_ne_zero 2 (kappa_pos c).ne')]

theorem scalar_vertex_dirichlet (C : Chart c) (z : Label) :
    let u := (rayPot C z 2).u
    Integrable (gradientSquare u) ∧ Integrable (fun x => vertexU C z x * quadraticSource z x) ∧
      (∫ x, gradientSquare u x) = c.kappa^4 * ∫ x, vertexU C z x * quadraticSource z x :=
  vertex_dirichlet C z ((quadratic_falls C z).integrable (by decide)) (scalar_vertex C z)

end QG.Geometry
