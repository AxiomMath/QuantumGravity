import QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
import QG.Scalar.Fields.Peierls.WaitGaugePropagation

/-! Radial trace divergence at an areal pole after the spatial equations. -/

noncomputable section

open Filter Matrix QG.ScalarModel QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (gamma_apply)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base radius pole_coords areal_inverse arealInverse gamma_areal gammaTable
  sphereFactor sphereFactor_pos from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- At an areal pole the radial trace divergence of a symmetric residual with
zero spatial block is twice its mixed component divided by the signed mixed
metric coefficient and the radius. -/
theorem seedMaster_backBianchi_radial_of_chart {K E : (ℝ × ℝ) → ℝ} {u r : ℝ}
    (hr : r ≠ 0) (hk : K (u,r) ≠ 0)
    (hK : ContDiffAt ℝ 1 K (u,r)) (hE : ContDiffAt ℝ 1 E (u,r)) {T : Metric4} :
    let p := facePastArealPole u r
    (∀ᶠ q in 𝓝 p, (T q).IsSymm) →
    (∀ᶠ q in 𝓝 p, ∀ i j : Index, i ≠ 0 → j ≠ 0 → T q i j = 0) →
    tensorTraceDivergence (facePastArealMetric K E) T p 1 = 2 * T p 0 1 / (K (u,r) * r) := by
  intro p hSym hZero
  let G := facePastArealMetric K E
  have hb : base p = (u,r) := (pole_coords u r).1
  have hrad : radius p = r := (pole_coords u r).2.1
  have hInv : (G p)⁻¹ = arealInverse (K (base p)) (E (base p))
      ((radius p)^2 * sphereFactor p) := areal_inverse (E := E) (hb.symm ▸ hk) (hrad.symm ▸ hr)
  have hΓ (i a j : Index) : connection G p a i j = gammaTable K E i p a j := by
    rw [← gamma_apply, gamma_areal (hb.symm ▸ hK.differentiableAt_one)
      (hb.symm ▸ hE.differentiableAt_one) (hb.symm ▸ hk) (hrad.symm ▸ hr)]
  have hValues (i j : Index) (hi : i ≠ 0) (hj : j ≠ 0) : T p i j = 0 :=
    hZero.self_of_nhds i j hi hj
  have hDerivs (i j k : Index) (hi : i ≠ 0) (hj : j ≠ 0) :
      d4 (fun q => T q i j) k p = 0 := by
    have he : (fun q => T q i j) =ᶠ[𝓝 p] fun _ => 0 := hZero.mono fun _ h => h i j hi hj
    simp only [d4, he.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  have hSymDeriv : d4 (fun q => T q 1 0) 1 p = d4 (fun q => T q 0 1) 1 p := by
    have he : (fun q => T q 1 0) =ᶠ[𝓝 p] (fun q => T q 0 1) :=
      hSym.mono fun _ h => h.apply 0 1
    simp only [d4, he.fderiv_eq]
  have hSymVal : T p 1 0 = T p 0 1 := hSym.self_of_nhds.apply 0 1
  change tensorTraceDivergence G T p 1 = _
  simp only [tensorTraceDivergence, covariantTensorDerivative, hInv, hΓ, Fin.sum_univ_four]
  norm_num [arealInverse, gammaTable, hValues, hDerivs, hSymDeriv, hSymVal, hb, hrad]
  field_simp [hk, hr, (sphereFactor_pos p).ne']
  ring

theorem seedMaster_backBianchi_mixedZero_of_chart {K E : (ℝ × ℝ) → ℝ} {u r : ℝ}
    (hr : r ≠ 0) (hk : K (u,r) ≠ 0)
    (hK : ContDiffAt ℝ 1 K (u,r)) (hE : ContDiffAt ℝ 1 E (u,r)) {T : Metric4} :
    let p := facePastArealPole u r
    (∀ᶠ q in 𝓝 p, (T q).IsSymm) →
    (∀ᶠ q in 𝓝 p, ∀ i j : Index, i ≠ 0 → j ≠ 0 → T q i j = 0) →
    tensorTraceDivergence (facePastArealMetric K E) T p 1 = 0 → T p 0 1 = 0 := by
  intro p hSym hZero hDiv
  rw [seedMaster_backBianchi_radial_of_chart hr hk hK hE hSym hZero] at hDiv
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hDiv).resolve_right (mul_ne_zero hk hr))).resolve_left
    (by norm_num)

end QG.Scalar.Laboratory
