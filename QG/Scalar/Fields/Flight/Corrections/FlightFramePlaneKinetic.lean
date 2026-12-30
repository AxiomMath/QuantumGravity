import QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumMixed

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

theorem flight_frame_plane_kinetic (c : Constants) (H : DensityValues) {ψ : ℝ}
    (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3))
    (n : Axis → ℝ) {P S : Mat3} (trace : P.trace = 0) (u v r s : ℝ) :
    let h := H.metric
    let a := Real.sqrt h.det
    let K := fun (A B : Mat3) (q p q' p' : ℝ) =>
      c.gamma/a * (dot3 A (h * B * h) - dot3 h A * dot3 h B / 2) +
        p * p' / (2 * a) +
        a / 2 * (∑ i, ∑ j, h⁻¹ i j * (n i * q) * (n j * q'))
    K P S u v r s + K S P r s u v =
      2 * c.gamma * ψ^2 * dot3 P S + ψ^2 * (∑ i, n i^2) * u * r + v*s / ψ^6 := by
  intro h a K
  have hh : h = ψ^4 • (1 : Mat3) := hH
  have ha : a = ψ^6 := by
    change Real.sqrt h.det = _
    rw [hh, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      show (ψ^4)^3 = (ψ^6)^2 by ring, Real.sqrt_sq (pow_nonneg hψ.le _)]
  have hi : h⁻¹ = (ψ^4)⁻¹ • (1 : Mat3) := by
    apply Matrix.inv_eq_left_inv
    rw [hh, smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero 4 hψ.ne'), mul_one, one_smul]
  have hTrace : dot3 h P = 0 := by
    rw [hh, dot3_scale, dot3_comm (1 : Mat3) P, trace_pair, trace, mul_zero]
  have hMul (B : Mat3) : h * B * h = (ψ^4)^2 • B := by
    rw [hh]
    simp [smul_smul, pow_two]
  have hDot (A B : Mat3) : dot3 A (h * B * h) = (ψ^4)^2 * dot3 A B := by
    rw [hMul, dot3_comm A ((ψ^4)^2 • B), dot3_scale, dot3_comm B A]
  have hGrad (q q' : ℝ) :
      (∑ i, ∑ j, h⁻¹ i j * (n i * q) * (n j * q')) =
        (ψ^4)⁻¹ * (∑ i, n i^2) * q * q' := by
    rw [hi]
    have hRow (i : Axis) :
        (∑ j, ((ψ^4)⁻¹ • (1 : Mat3)) i j * (n i * q) * (n j * q')) =
          (ψ^4)⁻¹ * (n i^2) * q * q' := by
      rw [Finset.sum_eq_single i]
      · simp [pow_two]
        ring
      · intro j _ hji
        simp [Ne.symm hji]
      · simp
    calc
      _ = ∑ i, (ψ^4)⁻¹ * (n i^2) * q * q' := Finset.sum_congr rfl fun i _ => hRow i
      _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [K, ha, hTrace, mul_zero, zero_mul, zero_div, sub_zero, hGrad, hDot, dot3_comm S P]
  field_simp [hψ.ne']
  ring

end QG.Scalar.Fields
