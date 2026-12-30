import QG.Scalar.Geometry.Radial.Evolution.RadialScalarSourceEquations
import QG.Scalar.Geometry.Radial.Regularity.RadialHighSourceAlgebra

/-! Fixed-order estimates for the two elliptic equations on a parameterized
stationary ray. The frozen factors use the actual radial inverse metric. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar

open QG.ScalarModel QG.Geometry QG.Canonical
open QG.Geometry.SpatialSimilarity (scalarResidual)

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {m : ℕ}

theorem radial_scalar_source_rays
    (c : Constants) (N : ι → ℝ) (hN : ∀ a, 0 ≤ N a)
    (y : ι → ℝ → Amp) (p : ι → ℝ → Potentials) (n : ScalarRay ι)
    (V : ι → ℝ → Vector3) (f b : ι → Function3)
    (hy : ∀ a s, SmoothEnergy (y a s))
    (hfb : ∀ a x, f a x * b a x = 1)
    (hEq : ∀ a, ∀ᶠ s : ℝ in 𝓝 0,
      let z := Energy.data (y a s)
      let G := z.metric c (p a s)
      ContDiff ℝ 2 (p a s).u ∧ (∀ j, ContDiff ℝ 2 ((p a s).Y j)) ∧
        ∀ x, 0 < (G x).det ∧ scalarResidual c z (p a s) x = 0 ∧
          (Hamiltonian.generator c z (p a s) (n a s) (V a s) x).momentum.trace = 0) :
    let z := fun a s => Energy.data (y a s)
    let G := fun a s => (z a s).metric c (p a s)
    let B : MatrixRay ι := fun a s x => (G a s x)⁻¹
    let P := fun a s => (z a s).momentum c (p a s)
    let D := fun a s x k => matD (G a s) k x
    let q := fun a s => (z a s).pi
    let A := fun k a s => partialD (z a s).phi k
    let dN := fun k a s => partialD (n a s) k
    let dV := fun k i a s => partialD (V a s i) k
    let EN := fun a s x k l => partialD (partialD (n a s) l) k x
    let R := fun a s x => ricci3 (G a s) x
    let F := fun a s x => flatConnectionDerivative (G a s) x
    CoefficientRay m N (fun a _ => f a) →
    CoefficientRay m N (fun a _ => b a) →
    (∀ a x, B a 0 x = b a x • (1 : Mat3)) →
    (∀ i j, CoefficientRay m N (fun a s x => G a s x i j)) →
    (∀ i j, CoefficientRay m N (fun a s x => B a s x i j)) →
    (∀ k i j, RateRay m N (fun a s x => D a s x k i j)) →
    (∀ i j, RateRay m N (fun a s x => P a s x i j)) →
    CoefficientRay m N (fun a s x => (G a s x).det⁻¹) →
    CoefficientRay m N (fun a s x => (Real.sqrt (G a s x).det)⁻¹) →
    RateRay m N q → (∀ k, RateRay m N (A k)) →
    CoefficientRay m N n → (∀ k, RateRay m N (dN k)) →
    (∀ k i, RateRay m N (dV k i)) →
    (∀ k l, BaseRate m (fun a s x => EN a s x k l)) →
    (∀ k l a x, DifferentiableAt ℝ (fun s => EN a s x k l) 0) →
    (∀ k l, BaseRate m (fun a s x => R a s x k l)) →
    (∀ k l a x, DifferentiableAt ℝ (fun s => R a s x k l) 0) →
    (∀ k l i j, BaseRate m (fun a s x => F a s x k l i j)) →
    (∀ k l i j a x, DifferentiableAt ℝ (fun s => F a s x k l i j) 0) →
    RateRay m N (fun a s x => grad2 (p a s).u x) ∧
      RateRay m N (fun a s x => grad2 (n a s) x) := by
  dsimp only
  intro hf hb hzero hH hB hD hP hd hv hq hA hn hdN hdV hEN hENd hR hRd hF hFd
  have hS := radial_shell_curvature_price c.gamma hN hH hB hP hd hq hA
  have hRest := radial_scalar_remainder_price hN hB hD hb hzero hF hFd
  have hL := (RateRay.fun_sum Finset.univ (fun i _ => RateRay.fun_sum Finset.univ
    (fun k _ => ((hP k i).mul hN (hdV k i)).add ((hP i k).mul hN (hdV k i))))).scale (-1)
  simp only [neg_one_smul] at hL
  have hGauge := radial_normalized_gauge_price c.gamma hN hH hB hP hD hb hzero hd hv
    hq hA hn hdN hR hRd hEN hENd hS hL
  have hFactor := (hf.mul hN hf).scale (1/2)
  constructor
  · refine ((hFactor.scale (-1)).mul_rate hN (hS.sub hRest)).eventuallyEq fun a x => ?_
    filter_upwards [hEq a] with s hs
    have he := radial_scalar_source_eq c (hy a s) (p a s) hs.1 x (hfb a x)
      (hs.2.2 x).1 (hs.2.2 x).2.1
    rw [he]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · refine (hFactor.mul_rate hN hGauge).eventuallyEq fun a x => ?_
    filter_upwards [hEq a] with s hs
    have he := radial_lapse_source_eq c (hy a s) (p a s) (n a s) (V a s) x
      (hfb a x) hs.2.1 (hs.2.2 x).1 (hs.2.2 x).2.1 (hs.2.2 x).2.2
    rw [he]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.add_apply]
    ring

end QG.Scalar.Geometry.Dirichlet.HighScalar
