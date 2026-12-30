import QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit
import QG.Scalar.Geometry.Spacetime.MixedVacuumLapse
import QG.Scalar.Geometry.Radial.Mesh.RadialMomentum

/-! Spatial scalar curvature on the positive locus of a conformal
metric and the corresponding polynomial lapse equation. -/

noncomputable section

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private partialD_gamma_at from QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit
open private admLapseAt from QG.Scalar.Geometry.Spacetime.MixedVacuumLapse

private theorem conformal_matrix_inv (h : ℝ) (hh : h ≠ 0) :
    (h • (1 : Mat3))⁻¹ = h⁻¹ • (1 : Mat3) := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_smul_comm, inv_mul_cancel₀ hh, Matrix.one_mul, one_smul]

private theorem conformal_matrix_det (h : ℝ) : (h • (1 : Mat3)).det = h^3 := by
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

theorem scalar3_conformal_metric {h : Function3} (hh : ContDiff ℝ 2 h) {x : Space3}
    (hx : h x ≠ 0) :
    2 * h x ^ 3 * scalar3 (fun y => h y • (1 : Mat3)) x =
      3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x := by
  let H : Metric3 := fun y => h y • (1 : Mat3)
  have hH (i j : Axis) : (fun y => H y i j) = fun y => h y * kr i j := by
    funext y
    simp only [H, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, kr]
  have hHs : MatSmooth 2 H := fun i j => by rw [hH]; exact hh.mul contDiff_const
  have hInv : (H x)⁻¹ = (h x)⁻¹ • (1 : Mat3) := conformal_matrix_inv _ hx
  have hIv (a b : Axis) : (H x)⁻¹ a b = (h x)⁻¹ * kr a b := by
    rw [hInv, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, kr]
  have hEntry (k a b : Axis) : entryD H k a b = fun z => partialD h k z * kr a b := by
    funext z
    unfold entryD
    rw [hH]
    change fderiv ℝ (fun y => h y * kr a b) z (axis k) = _
    rw [fderiv_mul_const (hh.differentiable (by decide) z), smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hEntryD (k l a b : Axis) : partialD (entryD H l a b) k x =
      partialD (partialD h l) k x * kr a b := by
    rw [hEntry]
    have hd := (partialD_smooth (m := 1) hh l).differentiable one_ne_zero x
    change fderiv ℝ (fun y => partialD h l y * kr a b) x (axis k) = _
    rw [fderiv_mul_const hd, smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hMatD (k : Axis) : matD H k x = partialD h k x • (1 : Mat3) := by
    ext a b
    change entryD H k a b x = _
    simp only [hEntry, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, kr]
  have hID (k a b : Axis) : (-((H x)⁻¹ * matD H k x * (H x)⁻¹)) a b =
      -((h x)⁻¹ * partialD h k x * (h x)⁻¹) * kr a b := by
    simp only [hInv, hMatD, smul_mul_smul_comm, Matrix.one_mul, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, kr, neg_mul]
  let C (v : Axis → ℝ) (a i j : Axis) :=
    (v i * kr a j + v j * kr a i - v a * kr i j) / 2
  let g (k : Axis) := partialD h k x
  let d (k l : Axis) := partialD (partialD h l) k x
  have hF (a i j : Axis) : flatGamma H a i j x = C g a i j := by
    simp only [flatGamma, hEntry, C, g]
  have hFD (k a i j : Axis) : partialD (flatGamma H a i j) k x = C (d k) a i j := by
    rw [partialD_flatGamma hHs, hEntryD, hEntryD, hEntryD]
  have hΓ (a i j : Axis) : gamma3 H x a i j = (h x)⁻¹ * C g a i j := by
    simp only [gamma_formula, hIv, hF, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp [kr, ite_mul]
  have hΓD (k a i j : Axis) : partialD (fun y => gamma3 H y a i j) k x =
      (h x)⁻¹ * C (d k) a i j - ((h x)⁻¹ * g k * (h x)⁻¹) * C g a i j := by
    have hdet : (H x).det ≠ 0 := by rw [show H x = h x • (1 : Mat3) by rfl, conformal_matrix_det]; exact pow_ne_zero _ hx
    rw [partialD_gamma_at hHs hdet]
    simp only [hID]
    simp only [hIv, hFD, hF, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, g]
    simp [kr, ite_mul, sub_eq_add_neg, neg_mul, mul_assoc]
  change 2 * h x ^ 3 * scalar3 H x = _
  simp only [scalar3, ricci3, hΓ, hΓD, hIv, grad2]
  norm_num [Fin.sum_univ_three, kr, C, g, d]
  field_simp [hx]
  ring

/-- The vacuum Hamiltonian on a positive conformal metric, with the
flat trace-free longitudinal momentum, in polynomial form. -/
theorem polynomial_lapse_of_conformal_vacuum {h : Function3} (hh : ContDiff ℝ 2 h)
    {x : Space3} (hx : 0 < h x) {P : Mat3} (hP : P.trace = 0)
    (hEq : admLapseAt units (fun y => h y • (1 : Mat3)) P 0 0 x = 0) :
    3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x =
      512 * Real.pi^2 * dot3 (h x • P) (h x • P) := by
  let H : Metric3 := fun y => h y • (1 : Mat3)
  let v := Real.sqrt (H x).det
  have hdet : (H x).det = h x^3 := conformal_matrix_det _
  have hv : 0 < v := Real.sqrt_pos.2 (hdet ▸ pow_pos hx 3)
  have hv₂ : v^2 = h x^3 := by
    rw [show v = Real.sqrt (H x).det from rfl, Real.sq_sqrt, hdet]
    exact hdet ▸ (pow_nonneg hx.le 3)
  have hz : dot3 (H x) P = 0 := by
    rw [dot3_trace, show H x = h x • (1 : Mat3) from rfl, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hP, smul_zero]
  have he : H x * P * H x = h x^2 • P := by
    simp only [H, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, pow_two]
  have hs : dot3 P (h x^2 • P) = dot3 (h x • P) (h x • P) := by
    simp only [dot3_trace, Matrix.mul_smul, Matrix.transpose_smul, smul_mul_smul_comm, Matrix.trace_smul,
      pow_two]
  simp only [admLapseAt, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
    add_zero, mul_zero, Finset.sum_const_zero] at hEq
  change units.gamma / v * (dot3 P (H x * P * H x) - (dot3 (H x) P)^2 / 2) -
    v / units.gamma * scalar3 H x = 0 at hEq
  rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero, he, hs] at hEq
  have hγ := (gamma_pos units).ne'
  have hR : units.gamma^2 * dot3 (h x • P) (h x • P) = h x^3 * scalar3 H x := by
    apply sub_eq_zero.mp
    have heq := congrArg (fun z => z * (v * units.gamma)) hEq
    have heq' : (((units.gamma / v) * dot3 (h x • P) (h x • P) -
        (v / units.gamma) * scalar3 H x) * (v * units.gamma)) = 0 := by
      simpa only [zero_mul] using heq
    field_simp [hv.ne', hγ] at heq'
    linear_combination heq' + scalar3 H x * (hv₂)
  rw [← scalar3_conformal_metric hh hx.ne']
  change 2 * h x^3 * scalar3 H x = _
  rw [mul_assoc, ← hR, show units.gamma = 16 * Real.pi by simp [Constants.gamma, units]]
  ring

end QG.Scalar.Geometry
