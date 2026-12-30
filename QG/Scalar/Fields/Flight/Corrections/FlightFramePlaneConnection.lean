import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigMixed

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

open private flatConnection flatConnection_rates flux_one_tt flux_scale
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigMixed
open private connFlux_scaled from QG.Scalar.Geometry.Dirichlet.InverseDensity

private def planeConnection (n : Axis → ℝ) (M : Mat3) : Axis → Axis → Axis → ℝ :=
  flatConnection (fun a i j => n a * M i j)

private theorem planeConnection_pair (n : Axis → ℝ) {Q R : Mat3}
    (hQ : Q.IsSymm) (hR : R.IsSymm) :
    let G := planeConnection n Q
    let J := planeConnection n R
    connectionPair 1 G J + connectionPair 1 J G =
      -((∑ i, n i ^ 2) * dot3 Q R) / 2 +
        (∑ l, (∑ i, n i * Q i l) * (∑ i, n i * R i l)) -
        Q.trace / 2 * (∑ l, n l * ((∑ i, n i * R i l) - n l * R.trace / 2)) -
        R.trace / 2 * (∑ l, n l * ((∑ i, n i * Q i l) - n l * Q.trace / 2)) := by
  have hConn (M : Mat3) (a i j : Axis) : planeConnection n M a i j =
      (n i * M a j + n j * M a i - n a * M i j) / 2 := rfl
  norm_num [hConn, connectionPair, dot3, Matrix.trace, Matrix.diag_apply, Matrix.one_apply,
    Axis, Fin.sum_univ_succ]
  simp only [hQ.apply 0 1, hQ.apply 0 2, hQ.apply 1 2, hR.apply 0 1, hR.apply 0 2, hR.apply 1 2]
  ring

private theorem connectionPair_scaled (a b : ℝ) (G J : Axis → Axis → Axis → ℝ) :
    connectionPair (a • (1 : Mat3)) (fun k i j => b * G k i j) (fun k i j => b * J k i j) =
      a * b^2 * connectionPair (1 : Mat3) G J := by
  simp only [connectionPair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem flight_frame_plane_connection (H : DensityValues) {ψ : ℝ} (hψ : 0 < ψ)
    (hH : H.metric = ψ^4 • (1 : Mat3)) (n : Axis → ℝ)
    {Q R : Mat3} (sym : Q.IsSymm) (trace : Q.trace = 0)
    (trans : ∀ j, (∑ i, n i * Q i j) = 0) (sym' : R.IsSymm)
    {D E : DensityRates} (hD : ∀ k i j, D.metricGrad k i j = n k * Q i j)
    (hE : ∀ k i j, E.metricGrad k i j = n k * R i j) :
    let C := Real.sqrt H.metric.det • H.metric⁻¹
    let G := connectionOfRates H.metric⁻¹ D
    let J := connectionOfRates H.metric⁻¹ E
    (∀ k, connFlux C G k = 0) ∧
      connectionPair C G J + connectionPair C J G =
        -((∑ i, n i ^ 2) * dot3 Q R) / (2 * ψ^6) := by
  intro C G J
  have hi : H.metric⁻¹ = (ψ^4)⁻¹ • (1 : Mat3) := by
    apply Matrix.inv_eq_left_inv
    rw [hH, smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero 4 hψ.ne'), mul_one, one_smul]
  have hd : Real.sqrt H.metric.det = ψ^6 := by
    rw [hH, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      show (ψ^4)^3 = (ψ^6)^2 by ring, Real.sqrt_sq (pow_nonneg hψ.le _)]
  have hC : C = ψ^2 • (1 : Mat3) := by
    change Real.sqrt H.metric.det • H.metric⁻¹ = _
    rw [hd, hi, smul_smul]
    congr 1
    field_simp [hψ.ne']
  let s := (ψ^4)⁻¹
  have hScaled (F : DensityRates) :
      connectionOfRates H.metric⁻¹ F = fun a i j => s * flatConnection F.metricGrad a i j := by
    funext a i j
    rw [hi, ← flatConnection_rates F]
    simp only [connectionOfRates, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, s]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hG : G = fun a i j => s * planeConnection n Q a i j := by
    change connectionOfRates H.metric⁻¹ D = _
    rw [hScaled D, show D.metricGrad = _ from funext fun a => funext fun i => funext (hD a i)]
    rfl
  have hJ : J = fun a i j => s * planeConnection n R a i j := by
    change connectionOfRates H.metric⁻¹ E = _
    rw [hScaled E, show E.metricGrad = _ from funext fun a => funext fun i => funext (hE a i)]
    rfl
  have hFlux (k : Axis) : connFlux 1 (planeConnection n Q) k = 0 := by
    change connFlux 1 (flatConnection (fun a i j => n a * Q i j)) k = 0
    apply flux_one_tt
    · intro a i j
      exact congrArg (n a * ·) (sym.apply j i)
    · intro a
      rw [← Finset.mul_sum, show (∑ i, Q i i) = 0 from trace, mul_zero]
    · exact trans
  have hPair : connectionPair 1 (planeConnection n Q) (planeConnection n R) +
      connectionPair 1 (planeConnection n R) (planeConnection n Q) =
        -((∑ i, n i ^ 2) * dot3 Q R) / 2 := by
    rw [planeConnection_pair n sym sym']
    simp only [trace, trans, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_div, sub_zero]
  constructor
  · intro k
    rw [hC, hG, connFlux_scaled, flux_scale, hFlux k, mul_zero, mul_zero]
  · rw [hC, hG, hJ, connectionPair_scaled, connectionPair_scaled, ← mul_add, hPair]
    dsimp only [s]
    field_simp [hψ.ne']

end QG.Scalar.Fields
