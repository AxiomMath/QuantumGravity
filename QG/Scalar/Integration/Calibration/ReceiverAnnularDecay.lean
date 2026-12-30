import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

/-! The fixed logarithmic radius factors in the annular receiver's
native energy bound are harmless at every strict power margin. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration

open QG.Scalar.Fields

/-- A fixed power of the native annular logarithm is negligible
against every positive power of the physical dilation. -/
theorem receiverAnnularLog_div_rpow_tendsto {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q) (k : ℕ) :
    Tendsto (fun L => rareReturn_annularLog δ L ^ k / L ^ q) atTop (𝓝 0) := by
  let a := 1 + 2 / δ
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : Tendsto (fun L : ℝ => 2 + a * L) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2 (tendsto_id.const_mul_atTop ha)
  have hlog : Tendsto (fun L : ℝ => (Real.log (2 + a * L)) ^ k / (2 + a * L) ^ q) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Function.comp_def] using
      ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hq).tendsto_div_nhds_zero.comp hL)
  have hRatio : Tendsto (fun L : ℝ => (2 * L⁻¹ + a) ^ q) atTop (𝓝 (a ^ q)) := by
    have h := (tendsto_inv_atTop_zero.const_mul (2 : ℝ)).add_const a
    rw [mul_zero, zero_add] at h
    exact (Real.continuousAt_rpow_const _ _ (Or.inl ha.ne')).tendsto.comp h
  have h := hlog.mul hRatio
  rw [zero_mul] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact div_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) (Real.rpow_nonneg hL.le _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      (Real.tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop (1 : ℝ))]
      with L hpos hlog
    change 1 ≤ Real.log (2 + a * L) at hlog
    have hs : 1 ≤ Real.sqrt (Real.log (2 + a * L)) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlog
    have hsq : Real.sqrt (Real.log (2 + a * L)) ≤ Real.log (2 + a * L) := by
      nlinarith only [Real.sq_sqrt (zero_le_one.trans hlog), hs]
    have hb : 0 < 2 + a * L := by positivity
    have heq : 2 * L⁻¹ + a = (2 + a * L) / L := by field_simp
    rw [show rareReturn_annularLog δ L = Real.sqrt (Real.log (2 + a * L)) from max_eq_right hs,
      heq, Real.div_rpow hb.le hpos.le]
    have hCancel : Real.log (2 + a * L) ^ k / (2 + a * L) ^ q *
        ((2 + a * L) ^ q / L ^ q) = Real.log (2 + a * L) ^ k / L ^ q := by
      field_simp [(Real.rpow_pos_of_pos hb q).ne', (Real.rpow_pos_of_pos hpos q).ne']
    rw [hCancel]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq _)
      (Real.rpow_nonneg hpos.le _)

/-- The polynomial remainder from an order-`m` annular energy bound
still tends to zero after restoring any physical multiplier below
the strict power margin. -/
theorem receiverAnnularEnergy_scaled_tendsto {δ p : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hp : p + 1 < (2 : ℝ) * m) (k : ℕ) (C : ℝ) :
    Tendsto (fun L => L ^ p * (C * L * rareReturn_annularLog δ L ^ k / L ^ (2*m)))
      atTop (𝓝 0) := by
  let q := 2 * (m : ℝ) - (p + 1)
  have hq : 0 < q := sub_pos.mpr hp
  have h := (receiverAnnularLog_div_rpow_tendsto hδ hq k).const_mul C
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hD : L ^ (2*m) = L ^ (p+1) * L ^ q := by
    rw [← Real.rpow_add hL, show p + 1 + q = 2 * (m : ℝ) by dsimp [q]; ring]
    have hCast : ((2*m : ℕ) : ℝ) = 2 * (m : ℝ) := by norm_cast
    rw [← hCast, Real.rpow_natCast]
  have hM : L ^ (p+1) = L ^ p * L := by rw [Real.rpow_add hL, Real.rpow_one]
  rw [hD, hM]
  field_simp [hL.ne', (Real.rpow_pos_of_pos hL p).ne', (Real.rpow_pos_of_pos hL q).ne']

end QG.Scalar.Integration
