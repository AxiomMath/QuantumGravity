import QG.Scalar.Scattering.PhaseSpace.Rest
import QG.Scalar.Scattering.Collision.Angular.Edge

/-! The exact interior scalar angular kernel at sufficiently small collision scale. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace Classical

namespace QG.Scalar.Scattering
open ScalarModel

private theorem scalar_direction_norm {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖(1 - 2 * r) • axis 2 + Real.sqrt (4 * r * (1 - r)) • axis 0‖ = 1 := by
  have h20 : ⟪axis 2, axis 0⟫_ℝ = 0 := by
    norm_num [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have h02 : ⟪axis 0, axis 2⟫_ℝ = 0 := (real_inner_comm _ _).trans h20
  have hs := Real.sq_sqrt (show 0 ≤ 4 * r * (1 - r) by
    exact mul_nonneg (mul_nonneg (by norm_num) hr.1.le) (sub_nonneg.mpr hr.2.le))
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h20, h02]
  have haxis (j : Axis) : ‖axis j‖ = 1 := by simp [axis]
  simp only [norm_smul, haxis, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith only [hs]

private theorem angularSS_unwindowed (c : Constants) (A : CollisionData)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hwin : let d := r * (1 - r)
      let w := ξ * Real.sqrt (1 - d)
      w ≤ A.edge ∧ A.zeta (w / A.edge) = 1 ∧ edgeQ A.χ w (d / (1 - d) ^ (3 / 2 : ℝ)) = 1) :
    let d := r * (1 - r)
    angularSS c A ξ r = 4 * Real.pi * ξ * (d⁻¹ - 2 + d) + (loopInput ξ r A.μ A.contact).re := by
  let d := r * (1 - r)
  let w := ξ * Real.sqrt (1 - d)
  let v₀ := d / (1 - d) ^ (3 / 2 : ℝ)
  let m := c.mass * Real.sqrt ξ
  let n := (1 - 2 * r) • axis 2 + Real.sqrt (4 * r * (1 - r)) • axis 0
  let u : Angle := ⟨axis 2, by simp [axis]⟩
  let v : Angle := ⟨n, by
    simpa only [Metric.mem_sphere, dist_zero_right] using scalar_direction_norm hr⟩
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)
  have hξ' : c.G * invariantMass (total (opposite m u.val)) ^ 2 / c.hbar = ξ := by
    rw [opposite_total m hm u, invariantMass_rest m hm.le]
    dsimp only [m, Constants.mass]
    rw [mul_pow, Real.sq_sqrt (div_nonneg c.quantum.le c.gravity.le), Real.sq_sqrt hξ.le]
    field_simp [c.gravity.ne', c.quantum.ne']
  have hdir (a : Angle) : unitDirection (opposite m a.val 0) = a.val := by
    have ha : ‖a.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using a.property
    change unitDirection ((m / 2) • a.val) = a.val
    rw [unitDirection, norm_smul, Real.norm_of_nonneg (half_pos hm).le, ha, mul_one,
      inv_smul_smul₀ (half_pos hm).ne']
  have hlead : lead (fun _ : Fin 2 => sc) = 0 := by simp [lead]
  have hcos : pairCos (opposite m u.val) (opposite m v.val) (fun _ => sc) (fun _ => sc) =
      1 - 2 * r := by
    simp only [pairCos, opposite_total m hm u, rest_at_rest m hm, hlead, nullVec, hdir]
    change ⟪axis 2, n⟫_ℝ = _
    have h22 : ⟪axis 2, axis 2⟫_ℝ = 1 := by simp [axis]
    have h20 : ⟪axis 2, axis 0⟫_ℝ = 0 := by
      norm_num [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp only [n, inner_add_right, real_inner_smul_right, h22, h20, mul_one, mul_zero, add_zero]
  have hd : 0 < d := mul_pos hr.1 (sub_pos.mpr hr.2)
  have hb : 0 < 1 - d := by
    dsimp only [d]
    nlinarith only [sq_nonneg (r - 1 / 2)]
  have hpow : (1 - d) ^ (3 / 2 : ℝ) = Real.sqrt (1 - d) * (1 - d) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hb.ne', ← Real.sqrt_eq_rpow]
  have hz : 4 * w / v₀ = 4 * ξ * (d⁻¹ - 2 + d) := calc
    _ = 4 * ξ * (1 - d) ^ 2 / d := by
      dsimp only [w, v₀]
      rw [div_div_eq_mul_div, hpow]
      congr 1
      calc
        _ = 4 * ξ * Real.sqrt (1 - d) ^ 2 * (1 - d) := by ring
        _ = _ := by rw [Real.sq_sqrt hb.le]; ring
    _ = _ := by
      field_simp [hd.ne']
      ring
  change (pairKernel A c true (opposite m u.val) (opposite m v.val)
    (fun _ => sc) (fun _ => sc)).re =
      4 * Real.pi * ξ * (d⁻¹ - 2 + d) + (loopInput ξ r A.μ A.contact).re
  unfold pairKernel
  dsimp only
  rw [hξ', hcos, show (1 - (1 - 2 * r)) / 2 = r by ring]
  obtain ⟨hw, hα, hQ⟩ := hwin
  have hscalar : allScalar (fun _ : Fin 2 => sc) := fun _ => rfl
  simp only [hscalar, true_and, ite_true, Complex.ofReal_re]
  change A.zeta (w / A.edge) * (Real.pi * (4 * w / v₀) *
      (if w ≤ A.edge then edgeQ A.χ w v₀ else 0) +
    (if w ≤ A.edge then edgeQ A.χ w v₀ else 0) ^ 2 * (loopInput ξ r A.μ A.contact).re) +
      (1 - A.zeta (w / A.edge)) * Real.pi * A.u (4 * w / v₀) = _
  rw [ite_eq_left hw, hQ, hα, hz]
  simp only [mul_one, one_pow, one_mul, sub_self, zero_mul, add_zero]
  ring

/-- On compact subsets of the open angular interval, the scalar cutoff is exactly
one at sufficiently small positive scale. -/
theorem angularSS_hard (c : Constants) (A : CollisionData) {K : Set ℝ}
    (hK : IsCompact K) (h : K ⊆ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ r ∈ K,
      let d := r * (1 - r)
      angularSS c A ξ r = 4 * Real.pi * ξ * (d⁻¹ - 2 + d) + (loopInput ξ r A.μ A.contact).re := by
  by_cases hne : K.Nonempty
  · have hc : Continuous (fun r : ℝ => r * (1 - r)) := by fun_prop
    obtain ⟨s, hs, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    let δ := s * (1 - s)
    have hδ : 0 < δ := mul_pos (h hs).1 (sub_pos.mpr (h hs).2)
    obtain ⟨ε, hε, hcut⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (edgeQ_uniform A δ hδ)
    filter_upwards [Ioc_mem_nhdsGT (lt_min hε (half_pos A.small.2.1))] with ξ hξ
    intro r hrK
    have hr := h hrK
    let d := r * (1 - r)
    let w := ξ * Real.sqrt (1 - d)
    let v₀ := d / (1 - d) ^ (3 / 2 : ℝ)
    have hd : 0 < d := mul_pos hr.1 (sub_pos.mpr hr.2)
    have hb : 0 < 1 - d := by
      dsimp only [d]
      nlinarith only [sq_nonneg (r - 1 / 2)]
    have hw : 0 < w := mul_pos hξ.1 (Real.sqrt_pos.mpr hb)
    have hwξ : w ≤ ξ :=
      mul_le_of_le_one_right hξ.1.le (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [hd]⟩)
    have hwε : w ≤ ε := hwξ.trans (hξ.2.trans (min_le_left _ _))
    have hwedge : w ≤ A.edge / 2 := hwξ.trans (hξ.2.trans (min_le_right _ _))
    have hv₀ : δ ≤ v₀ := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hb _)).mpr
      refine le_trans (mul_le_of_le_one_right hδ.le ?_) (hmin hrK)
      exact Real.rpow_le_one hb.le (sub_le_self _ hd.le) (by norm_num)
    have hα : A.zeta (w / A.edge) = 1 := by
      have hratio : w / A.edge ≤ 1 / 2 := (div_le_iff₀ A.small.2.1).mpr (by linarith only [hwedge])
      rw [CollisionData.zeta, A.step.2.1 _ (by linarith only [hratio]), sub_zero]
    exact angularSS_unwindowed c A hξ.1 hr
      ⟨hwedge.trans (half_le_self A.small.2.1.le), hα, hcut ⟨hw, hwε⟩ v₀ hv₀⟩
  · exact Eventually.of_forall fun _ r hr => (hne ⟨r, hr⟩).elim

end QG.Scalar.Scattering
