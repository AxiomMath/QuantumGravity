import QG.Scalar.Scattering.Collision.Angular.ScalarHard

/-! Normalization of the labelled scalar action against the two-body kernel. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

theorem scalar_mandelstam_normalization (c : Constants) (m r : ℝ)
    (hm : m ≠ 0) (hr : r ≠ 0) (hy : 1 - r ≠ 0) :
    let S := m ^ 2
    let T := -S * r
    let U := -S * (1 - r)
    let d := r * (1 - r)
    c.vertex ^ 2 / 4 * (T * U / S + S * U / T + S * T / U) / 2 =
      4 * Real.pi * (c.G * m ^ 2 / c.hbar) * (d⁻¹ - 2 + d) := by
  dsimp only
  rw [Constants.vertex, Real.sq_sqrt (by positivity [c.gravity, c.quantum, Real.pi_pos])]
  field_simp [hm, hr, hy, c.quantum.ne']
  ring

theorem pairKernel_scalar_plateau (A : CollisionData) (c : Constants)
    (adjusted : Bool) (p q : Shell 2) (i j : Spins 2)
    (hi : allScalar i) (hj : allScalar j)
    (hr : (1 - pairCos p q i j) / 2 ∈ Set.Ioo (0 : ℝ) 1)
    (hwin : let r := (1 - pairCos p q i j) / 2
      let d := r * (1 - r)
      let w := (c.G * invariantMass (total p) ^ 2 / c.hbar) * Real.sqrt (1 - d)
      w ≤ A.edge ∧ A.zeta (w / A.edge) = 1 ∧
        edgeQ A.χ w (d / (1 - d) ^ (3 / 2 : ℝ)) = 1) :
    let m := invariantMass (total p)
    let ξ := c.G * m ^ 2 / c.hbar
    let r := (1 - pairCos p q i j) / 2
    let d := r * (1 - r)
    pairKernel A c adjusted p q i j =
      ((4 * Real.pi * ξ * (d⁻¹ - 2 + d) + (loopInput ξ r A.μ A.contact).re : ℝ) : ℂ) := by
  intro m ξ r d
  let w := ξ * Real.sqrt (1 - d)
  let v := d / (1 - d) ^ (3 / 2 : ℝ)
  have hd : 0 < d := mul_pos hr.1 (sub_pos.mpr hr.2)
  have hb : 0 < 1 - d := by
    dsimp only [d]
    nlinarith only [sq_nonneg (r - 1 / 2)]
  have hpow : (1 - d) ^ (3 / 2 : ℝ) = Real.sqrt (1 - d) * (1 - d) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hb.ne', ← Real.sqrt_eq_rpow]
  have hz : 4 * w / v = 4 * ξ * (d⁻¹ - 2 + d) := calc
    _ = 4 * ξ * (1 - d) ^ 2 / d := by
      dsimp only [w, v]
      rw [div_div_eq_mul_div, hpow]
      congr 1
      calc
        _ = 4 * ξ * Real.sqrt (1 - d) ^ 2 * (1 - d) := by ring
        _ = _ := by rw [Real.sq_sqrt hb.le]; ring
    _ = _ := by
      field_simp [hd.ne']
      ring
  obtain ⟨hw, hα, hQ⟩ := hwin
  unfold pairKernel
  dsimp only
  rw [ite_eq_left ⟨hi, hj⟩]
  change ((A.zeta (w / A.edge) * (Real.pi * (4 * w / v) *
      (if w ≤ A.edge then edgeQ A.χ w v else 0) +
    (if w ≤ A.edge then edgeQ A.χ w v else 0) ^ 2 * (loopInput ξ r A.μ A.contact).re) +
      (1 - A.zeta (w / A.edge)) * Real.pi * A.u (4 * w / v) : ℝ) : ℂ) = _
  rw [ite_eq_left hw, hQ, hα, hz]
  simp only [mul_one, one_pow, one_mul, sub_self, zero_mul, add_zero]
  congr 1
  ring

end QG.Scalar.Scattering
