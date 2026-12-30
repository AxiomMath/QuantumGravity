import QG.Scalar.Geometry.Radial.Evolution.RadialScalarPolynomialPrice
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedScalarHessian

/-! Exact equations for the two scalar Laplacians on the selected ADM ray. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Geometry.SpatialSimilarity (scalarResidual)

set_option backward.isDefEq.respectTransparency false

theorem radial_scalar_source_eq (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (p : Potentials) (hu : ContDiff ℝ 2 p.u) (x : Space3) {f b : ℝ}
    (hfb : f * b = 1) (hd : 0 < ((Energy.data y).metric c p x).det)
    (hR : scalarResidual c (Energy.data y) p x = 0) :
    let z := Energy.data y
    let G := z.metric c p
    let H := G x
    let B := H⁻¹
    grad2 p.u x = (-(f ^ 2) / 2) *
      (radialOnShellCurvature c.gamma H.det⁻¹ H B (z.momentum c p x) (z.pi x)
        (fun k => partialD z.phi k x) -
        radialScalarRemainder b B (fun k => matD G k x) (flatConnectionDerivative G x)) := by
  dsimp only
  have hH : MatSmooth 2 ((Energy.data y).metric c p) := fun i j =>
    ((contDiff_const.add hu).mul contDiff_const).add
      (contDiff_const.mul (Energy.position_smooth hy (tt i j)))
  have hs := radial_scalar_jet_split _ hH hd.ne' b
  rw [radial_flatRicci_trace_energyData c hy p hu x,
    radial_scalar_constraint_normalized c (Energy.data y) p x hd hR] at hs
  rw [hs]
  linear_combination -(grad2 p.u x) * (f * b + 1) * hfb

theorem radial_lapse_source_eq (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (p : Potentials) (n : Function3) (V : Vector3) (x : Space3) {f b : ℝ}
    (hfb : f * b = 1) (hY : ∀ j, ContDiff ℝ 2 (p.Y j))
    (hd : 0 < ((Energy.data y).metric c p x).det)
    (hR : scalarResidual c (Energy.data y) p x = 0)
    (hg : (Hamiltonian.generator c (Energy.data y) p n V x).momentum.trace = 0) :
    let z := Energy.data y
    let G := z.metric c p
    let H := G x
    let B := H⁻¹
    let P := z.momentum c p x
    grad2 n x = (f ^ 2 / 2) *
      radialNormalizedGaugeSource c.gamma b H.det⁻¹ (Real.sqrt H.det)⁻¹ H B P
        (fun k => matD G k x) (z.pi x) (fun k => partialD z.phi k x) (n x)
        (fun j => partialD n j x) (fun k l => partialD (partialD n l) k x)
        (ricci3 G x)
        (radialOnShellCurvature c.gamma H.det⁻¹ H B P (z.pi x) (fun k => partialD z.phi k x))
        (-(∑ i, ∑ k, (P k i * partialD (V i) k x + P i k * partialD (V i) k x))) := by
  dsimp only
  rw [← radial_gauge_constraint_normalized c hy p n V x b hY hd hR hg]
  linear_combination -(grad2 n x) * (f * b + 1) * hfb

theorem radial_hasDerivAt_grad2 {u : ℝ → Function3} {v : Function3}
    (x : Space3)
    (h : ∀ i, HasDerivAt (fun s => partialD (partialD (u s) i) i x)
      (partialD (partialD v i) i x) 0) :
    HasDerivAt (fun s => grad2 (u s) x) (grad2 v x) 0 :=
  HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h i

end QG.Scalar.Geometry.Dirichlet
