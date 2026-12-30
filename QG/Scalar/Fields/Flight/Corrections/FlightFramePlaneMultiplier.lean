import QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumMixed
import QG.Scalar.Geometry.Dirichlet.FlatRate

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

theorem flight_frame_plane_multiplier (c : Constants) (H : DensityValues) {ψ : ℝ}
    (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3)) (n : Axis → ℝ)
    {D : DensityRates} {u : ℝ} {v : Axis → ℝ}
    (hD : ∀ k i j, D.metricGrad k i j = n k * (u * kr i j))
    (hP : ∀ i j, D.momentum i j =
      n i * v j + n j * v i - (2/3) * kr i j * ∑ k, n k * v k)
    (s : ℝ) (w : Axis → ℝ) :
    let E : DensityRates := ⟨0,0,0,0,fun i => n i * s,fun i j => n i * w j⟩
    densityRatePair c H D E + densityRatePair c H E D =
      -2 * (∑ i, n i ^ 2) * u * s / (c.gamma * ψ^2) +
        2 * ψ^4 * ((∑ i, n i ^ 2) * (∑ j, v j * w j) +
          (∑ i, n i * v i) * (∑ j, n j * w j) / 3) := by
  intro E
  have hInv : H.metric⁻¹ = (ψ ^ 4)⁻¹ • (1 : Mat3) := by
    apply Matrix.inv_eq_left_inv
    rw [hH, smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero 4 hψ.ne'), mul_one, one_smul]
  have hVol : Real.sqrt H.metric.det = ψ ^ 6 := by
    rw [hH, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      show (ψ ^ 4) ^ 3 = (ψ ^ 6) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hψ.le _)]
  have hCo : Real.sqrt H.metric.det • H.metric⁻¹ = ψ ^ 2 • (1 : Mat3) := by
    rw [hVol, hInv, smul_smul]
    congr 1
    field_simp [hψ.ne']
  have hFlux (i : Axis) :
      connFlux (Real.sqrt H.metric.det • H.metric⁻¹) (connectionOfRates H.metric⁻¹ D) i =
        -2 * n i * u / ψ ^ 2 := by
    rw [hCo, hInv]
    fin_cases i <;>
      norm_num [connFlux, connectionOfRates, hD, Matrix.one_apply, kr, Axis,
        Fin.sum_univ_succ] <;> field_simp [hψ.ne'] <;> ring
  have hConnE : connectionOfRates H.metric⁻¹ E = 0 := by
    funext i j k
    simp [connectionOfRates, E]
  have hMomE : E.momentum = 0 := rfl
  have hScalarE : E.scalarMomentum = 0 := rfl
  have hGradE : E.scalarGrad = 0 := rfl
  have hLeft : densityRatePair c H D E =
      (∑ i, connFlux (Real.sqrt H.metric.det • H.metric⁻¹)
        (connectionOfRates H.metric⁻¹ D) i * (n i * s)) / c.gamma := by
    simp [densityRatePair, connectionPair, hConnE, hMomE, hScalarE, hGradE, dot3,
      show E.lapseGrad = fun i => n i * s from rfl]
  have hRight : densityRatePair c H E D = dot3 (metricLieOfRates H E) D.momentum := by
    simp [densityRatePair, connectionPair, connFlux, hConnE, hMomE, hScalarE, hGradE, dot3]
  have hLie (i j : Axis) : metricLieOfRates H E i j = ψ ^ 4 * (n i * w j + n j * w i) := by
    simp [metricLieOfRates, hH, E, Matrix.one_apply, Finset.sum_add_distrib,
      mul_ite, ite_mul, mul_left_comm, mul_add]
  have hShift : dot3 (metricLieOfRates H E) D.momentum =
      2 * ψ ^ 4 * ((∑ i, n i ^ 2) * (∑ j, v j * w j) +
        (∑ i, n i * v i) * (∑ j, n j * w j) / 3) := by
    norm_num [dot3, hLie, hP, kr, Axis, Fin.sum_univ_succ]
    ring
  rw [hLeft, hRight, hShift]
  simp only [hFlux]
  congr 1
  norm_num [Axis, Fin.sum_univ_succ]
  field_simp [hψ.ne', (gamma_pos c).ne']
  ring

end QG.Scalar.Fields
