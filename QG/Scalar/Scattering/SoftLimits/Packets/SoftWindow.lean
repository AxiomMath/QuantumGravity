import QG.Scalar.Scattering.Shifts.HardShiftWindow

/-! The window and logarithmic scale along the soft dilation. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow

/-- Each window price tends to zero along the soft dilation, so all four
factors in the hard-shift mask are eventually one. -/
theorem hardShiftMask_soft (c : Constants) {B : ℝ} (hB : 0 < B)
    {ι : Type*} {l : Filter ι} {a e m r : ι → ℝ} {E M R : ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (he : Tendsto e l (𝓝 E))
    (hm : Tendsto m l (𝓝 M)) (hr : Tendsto r l (𝓝 R))
    (hE : 0 < E) (hM : 0 < M) (hR : 0 < R) :
    ∀ᶠ n in l, hardShiftMask c B (a n * e n, a n * m n, a n ^ 6 * r n) = 1 := by
  let v (n : ι) : Window := (a n * e n, a n * m n, a n ^ 6 * r n)
  have hc := hardShift_mass_pos c
  have haZero : Tendsto a l (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have haPos : ∀ᶠ n in l, 0 < a n := ha.eventually self_mem_nhdsWithin
  have hePos : ∀ᶠ n in l, 0 < e n := he.eventually_const_lt hE
  have hmPos : ∀ᶠ n in l, 0 < m n := hm.eventually_const_lt hM
  have hrPos : ∀ᶠ n in l, 0 < r n := hr.eventually_const_lt hR
  have hEnergy : Tendsto (fun n => (v n).1) l (𝓝 0) := by
    simpa only [zero_mul] using haZero.mul he
  have hBoost : Tendsto (fun n => boostPrice c (v n)) l (𝓝 0) := by
    have h := ((he.div hm hM.ne').pow 4).mul (hEnergy.div_const c.mass)
    simp only [zero_div, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [haPos, hmPos] with n han hmn
    change (e n / m n)^4 * (a n * e n / c.mass) =
      (a n * e n / (a n * m n))^4 * (a n * e n / c.mass)
    rw [mul_div_mul_left _ _ han.ne']
  have hLower : Tendsto (fun n => radiusLowerPrice c (v n)) l (𝓝 0) := by
    have h := haZero.mul (((he.div_const c.mass).pow 6).mul (he.div hr hR.ne'))
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [haPos, hePos, hrPos] with n han hen hrn
    change a n * ((e n / c.mass)^6 * (e n / r n)) =
      (a n * e n / c.mass)^6 / (a n ^ 6 * r n / (a n * e n))
    field_simp [han.ne', hen.ne', hrn.ne', hc.ne']
  have hUpper : Tendsto (fun n => radiusUpperPrice c (v n)) l (𝓝 0) := by
    have h := haZero.mul ((hr.div he hE.ne').div ((he.div_const c.mass).pow 4)
      (pow_ne_zero _ (div_pos hE hc).ne'))
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [haPos, hePos] with n han hen
    change a n * ((r n / e n) / (e n / c.mass)^4) =
      (a n ^ 6 * r n / (a n * e n)) / (a n * e n / c.mass)^4
    field_simp [han.ne', hen.ne', hc.ne']
  filter_upwards [hEnergy.eventually_lt_const (div_pos hB (by norm_num : 0 < (4 : ℝ))),
    hBoost.eventually_lt_const (by norm_num : (0 : ℝ) < 1/16),
    hLower.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
    hUpper.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)] with n hEn hBn hLn hUn
  change hardShiftMask c B (v n) = 1
  have hEnergyArg : 1 ≤ 3 - 8 * (v n).1 / B := by
    have h := (div_le_iff₀ hB).mpr (show 8 * (v n).1 ≤ 2 * B by linarith only [hEn])
    linarith only [h]
  unfold hardShiftMask
  rw [Real.smoothTransition.one_of_one_le hEnergyArg,
    Real.smoothTransition.one_of_one_le (by linarith only [hBn] : 1 ≤ (16/15) * (1 - boostPrice c (v n))),
    Real.smoothTransition.one_of_one_le (by linarith only [hLn] : 1 ≤ 2 * (1 - radiusLowerPrice c (v n))),
    Real.smoothTransition.one_of_one_le (by linarith only [hUn] : 1 ≤ 2 * (1 - radiusUpperPrice c (v n)))]
  norm_num

/-- Multiplying the dilation by an energy factor with a positive limit
changes the diverging logarithmic scale by a bounded additive term. -/
theorem hardShift_logFactor_soft (c : Constants) {ι : Type*} {l : Filter ι}
    {a e : ι → ℝ} {E : ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (he : Tendsto e l (𝓝 E)) (hE : 0 < E) :
    Tendsto (fun n => (1 + |Real.log (a n)|) / (1 + |Real.log (a n * e n / c.mass)|))
      l (𝓝 1) := by
  let p (n : ι) := a n * e n / c.mass
  let q (n : ι) := e n / c.mass
  let D (n : ι) := 1 + |Real.log (p n)|
  have hc := hardShift_mass_pos c
  have haZero : Tendsto a l (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have haPos : ∀ᶠ n in l, 0 < a n := ha.eventually self_mem_nhdsWithin
  have hePos : ∀ᶠ n in l, 0 < e n := he.eventually_const_lt hE
  have hpZero : Tendsto p l (𝓝 0) := by
    simpa only [zero_mul, zero_div] using (haZero.mul he).div_const c.mass
  have hpRight : Tendsto p l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hpZero, ?_⟩
    filter_upwards [haPos, hePos] with n han hen
    exact div_pos (mul_pos han hen) hc
  have haLog : Tendsto (fun n => Real.log (a n)) l atBot := Real.tendsto_log_nhdsGT_zero.comp ha
  have hpLog : Tendsto (fun n => Real.log (p n)) l atBot := Real.tendsto_log_nhdsGT_zero.comp hpRight
  have hD : Tendsto D l atTop := by
    have hNeg : Tendsto (fun n => -Real.log (p n)) l atTop := tendsto_neg_atBot_atTop.comp hpLog
    refine (tendsto_atTop_add_const_left _ 1 hNeg).congr' ?_
    filter_upwards [hpLog.eventually_le_atBot 0] with n hn
    change 1 + -Real.log (p n) = 1 + |Real.log (p n)|
    rw [abs_of_nonpos hn]
  have hqLog : Tendsto (fun n => Real.log (q n)) l (𝓝 (Real.log (E / c.mass))) :=
    (Real.continuousAt_log (div_pos hE hc).ne').tendsto.comp (he.div_const c.mass)
  have hRatio : Tendsto (fun n => 1 + Real.log (q n) / D n) l (𝓝 1) := by
    simpa only [add_zero] using (hqLog.div_atTop hD).const_add 1
  refine hRatio.congr' ?_
  filter_upwards [haPos, hePos, haLog.eventually_le_atBot 0, hpLog.eventually_le_atBot 0] with
    n han hen haLogn hpLogn
  change 1 + Real.log (q n) / (1 + |Real.log (p n)|) =
    (1 + |Real.log (a n)|) / (1 + |Real.log (p n)|)
  have hSum : Real.log (p n) = Real.log (a n) + Real.log (q n) := by
    rw [show p n = a n * q n from mul_div_assoc _ _ _, Real.log_mul han.ne' (div_pos hen hc).ne']
  rw [abs_of_nonpos hpLogn, abs_of_nonpos haLogn]
  have hDen : 1 + -Real.log (p n) ≠ 0 := by linarith only [hpLogn]
  calc
    _ = ((1 + -Real.log (p n)) + Real.log (q n)) / (1 + -Real.log (p n)) := by
      rw [add_div, div_self hDen]
    _ = _ := by
      congr 1
      linarith only [hSum]

end QG.Scalar.Scattering
