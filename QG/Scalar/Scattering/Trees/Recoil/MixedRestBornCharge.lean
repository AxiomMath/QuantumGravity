import QG.Scalar.Scattering.Collision.Angular.AngularDeflectionBound

/-! The infrared multiplier tends to one at every interior relative angle. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private edgeLong_le_pow from QG.Scalar.Scattering.Collision.Angular.AngularEdgeMeasure
open private hStar_pos' from QG.Scalar.Scattering.Collision.Angular.AngularDeflectionBound

/-- At fixed interior cosine the moving edge is eventually open and the
normalized charge tends to one on the positive mass parameter. -/
theorem tendsto_pairChargeMultiplier_one (A : CollisionData) {b : ℝ}
    (hb : b ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun t => pairChargeMultiplier A t b) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let r := (1-b)/2
  let d := r*(1-r)
  let w (t : ℝ) := t * Real.sqrt (1-d)
  let s := d / (1-d)^(3/2 : ℝ)
  let y (t : ℝ) := hStar * w t
  have hr₀ : 0 < r := by dsimp [r]; linarith [hb.2]
  have hr₁ : r < 1 := by dsimp [r]; linarith [hb.1]
  have hd₀ : 0 < d := mul_pos hr₀ (sub_pos.mpr hr₁)
  have hd₁ : d ≤ 1/4 := by dsimp [d]; nlinarith [sq_nonneg (r - 1/2)]
  have hroot : 0 < Real.sqrt (1-d) := Real.sqrt_pos.mpr (by linarith)
  have hroot₁ : Real.sqrt (1-d) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith)
  have hs : 0 < s := div_pos hd₀ (Real.rpow_pos_of_pos (by linarith) _)
  have hy0 : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [y, w, zero_mul, mul_zero] using
        (h.mul_const (Real.sqrt (1-d))).const_mul hStar
    · exact eventually_mem_nhdsWithin.mono fun t ht =>
        mul_pos hStar_pos' (mul_pos (show 0 < t from ht) hroot)
  apply (A.positive.2.2.2.2.1.comp hy0).congr'
  filter_upwards [Ioc_mem_nhdsGT (half_pos A.small.2.1),
    Ioc_mem_nhdsGT (half_pos hs), Ioc_mem_nhdsGT (Real.exp_pos (-1 : ℝ))]
    with t htE htS htL
  have hwpos : 0 < w t := mul_pos htE.1 hroot
  have hwt : w t ≤ t := mul_le_of_le_one_right htE.1.le hroot₁
  have hwE : w t ≤ A.edge := hwt.trans (htE.2.trans (half_le_self A.small.2.1.le))
  have hα : A.zeta (w t / A.edge) = 1 := by
    have h : 2 * (w t / A.edge) ≤ 1 := by
      rw [← mul_div_assoc]
      exact (div_le_one A.small.2.1).2 (by linarith [hwt, htE.2])
    rw [CollisionData.zeta, A.step.2.1 _ h, sub_zero]
  have hlong : edgeLong (w t) ≤ w t := by
    simpa only [Nat.cast_one, pow_one] using edgeLong_le_pow 1 hwpos (hwt.trans (by simpa using htL.2))
  have hQ : edgeQ A.χ (w t) s = 1 :=
    edgeQ_one A ⟨hwpos, hwE⟩ (by linarith [hlong, hwt, htS.2])
  change A.u (y t) / y t = _
  unfold pairChargeMultiplier
  change _ = A.zeta (w t / A.edge) * (if w t ≤ A.edge then edgeQ A.χ (w t) s else 0) *
    (A.u (y t) / y t) + (1 - A.zeta (w t / A.edge)) * _
  rw [hα, ite_eq_left hwE, hQ, one_mul, sub_self, zero_mul, add_zero]
  rw [one_mul]

theorem tendsto_mixedSchurScale_zero :
    Tendsto (fun t : ℝ => t * (1 + (Real.log (2 / t)) ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hs := (Real.continuous_sqrt.tendsto 0).comp ht
  rw [Real.sqrt_zero] at hs
  have hl := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog : Tendsto (fun t : ℝ => Real.sqrt t * Real.log (2/t)) (𝓝[>] 0) (𝓝 0) := by
    apply (show Tendsto (fun t : ℝ => Real.sqrt t * Real.log 2 - Real.log t * t ^ (1 / 2 : ℝ))
        (𝓝[>] 0) (𝓝 0) by simpa only [Function.comp_def, zero_mul, sub_zero] using (hs.mul_const (Real.log 2)).sub hl).congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht'
    have htp : 0 < t := ht'
    rw [Real.log_div (by norm_num) htp.ne', Real.sqrt_eq_rpow]
    ring
  apply (show Tendsto (fun t : ℝ => t + (Real.sqrt t * Real.log (2/t)) ^ 2)
      (𝓝[>] 0) (𝓝 0) by simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using ht.add (hlog.pow 2)).congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht'
  rw [mul_pow, Real.sq_sqrt (le_of_lt (show 0 < t from ht'))]
  ring

end QG.Scalar.Scattering
