import QG.Scalar.Scattering.Shifts.HardShiftPhysicalSampling

/-! Energy and angular support of the physical sampling density, with a
uniform logarithmic comparison on the dilated hard band. -/

noncomputable section

open Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

/-- Nonzero density restricts both the sampled energy and the sphere chord. -/
theorem hardShift_soft_support (c : Constants) (v q : Space3) (hq : q ≠ 0)
    (i : Fin 2) {e : ℝ} (he : 0 < e) (n : Angle) (t : ℝ) (n₀ : Angle)
    (h : hardShiftChartDensity c v q i e n t n₀ ≠ 0) :
    |t - e| ≤ 3 * ‖q‖ ∧ ‖n.val - n₀.val‖ ≤ 2 * (‖q‖ / e) := by
  let r := ‖q‖
  let ℓ := 1 + |Real.log (e / c.mass)|
  let θ := emissionAngle (hardShiftTriple (e, v) q n) i
  let β := e - r * θ
  let τ := r / e
  have hr : 0 < r := norm_pos_iff.mpr hq
  have hℓ : 1 ≤ ℓ := le_add_of_nonneg_right (abs_nonneg _)
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hτ : 0 < τ := div_pos hr he
  change hardShiftEnergyDensity β (r / ℓ) t * ENNReal.ofReal (angular τ n.val n₀) ≠ 0 at h
  have hJitter : |t - β| < (r / ℓ) / 2 := by
    apply lt_of_not_ge
    intro hfar
    exact h (by rw [hardShiftEnergyDensity_eq_zero (div_pos hr hℓ₀) hfar, zero_mul])
  have hCap : 1 - ⟪n.val, n₀.val⟫_ℝ < τ ^ 2 := by
    apply lt_of_not_ge
    intro hfar
    exact h (by rw [hardShift_angular_eq_zero τ n.val n₀ hτ.ne' hfar,
      ENNReal.ofReal_zero, mul_zero])
  constructor
  · have hβ : |β - e| ≤ 2 * r := by
      have hθ : θ ∈ Icc (0 : ℝ) 2 := hardShift_emissionAngle _ _
      dsimp only [β]
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hr, abs_of_nonneg hθ.1, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hθ.2 hr.le
    have hWidth : r / ℓ ≤ r := (div_le_iff₀ hℓ₀).mpr (by nlinarith only [hℓ, hr])
    have hTri := abs_sub_le t β e
    change |t - e| ≤ 3 * r
    linarith only [hJitter, hβ, hWidth, hTri, hr]
  · have hNorm : ‖n.val - n₀.val‖ ^ 2 = 2 * (1 - ⟪n.val, n₀.val⟫_ℝ) := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp n.property,
        mem_sphere_zero_iff_norm.mp n₀.property]
      ring
    change ‖n.val - n₀.val‖ ≤ 2 * τ
    nlinarith only [hNorm, hCap, hτ, sq_nonneg τ, norm_nonneg (n.val - n₀.val)]

/-- The logarithmic divisor is uniformly between L and 2L at hard
energies of order a. -/
theorem hardShift_soft_logs (c : Constants) {d D : ℝ} (hd : 0 < d) (hD : 0 < D) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), let L := (2 / 3 : ℝ) * (1 + |Real.log a|)
      0 < L ∧ ∀ e ∈ Icc (a * d) (a * D),
        L ≤ 1 + |Real.log (e / c.mass)| ∧ 1 + |Real.log (e / c.mass)| ≤ 2 * L := by
  let C := max |Real.log (d / c.mass)| |Real.log (D / c.mass)|
  have hm := planck_pos c
  have hLarge : ∀ᶠ a in 𝓝[>] (0 : ℝ), 3 * C ≤ |Real.log a| :=
    (Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(3 * C))).mono fun a ha => by
      linarith only [ha, neg_le_abs (Real.log a)]
  filter_upwards [self_mem_nhdsWithin, hLarge] with a ha₀ haLarge
  have ha : 0 < a := ha₀
  refine ⟨by positivity, ?_⟩
  intro e he
  have hde : d ≤ e / a := (le_div_iff₀ ha).mpr (by simpa only [mul_comm d a] using he.1)
  have heD : e / a ≤ D := (div_le_iff₀ ha).mpr (by simpa only [mul_comm D a] using he.2)
  have hq : 0 < (e / a) / c.mass := div_pos (hd.trans_le hde) hm
  have hBound : |Real.log ((e / a) / c.mass)| ≤ C := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans
      (Real.log_le_log (div_pos hd hm) (div_le_div_of_nonneg_right hde hm.le))),
      ((Real.log_le_log_iff hq (div_pos hD hm)).mpr
        (div_le_div_of_nonneg_right heD hm.le)).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩
  have hLog : Real.log (e / c.mass) =
      Real.log a + Real.log ((e / a) / c.mass) := by
    rw [show e / c.mass = a * ((e / a) / c.mass) by
      rw [← mul_div_assoc, mul_div_cancel₀ e ha.ne'], Real.log_mul ha.ne' hq.ne']
  have hUpper : |Real.log (e / c.mass)| ≤ |Real.log a| + C := by
    rw [hLog]
    exact (abs_add_le _ _).trans (add_le_add_right hBound _)
  have hLower : |Real.log a| ≤ |Real.log (e / c.mass)| + C := by
    calc
      _ = |Real.log (e / c.mass) - Real.log ((e / a) / c.mass)| := by
        rw [hLog, add_sub_cancel_right]
      _ ≤ |Real.log (e / c.mass)| + |Real.log ((e / a) / c.mass)| := abs_sub _ _
      _ ≤ _ := add_le_add_right hBound _
  constructor <;> linarith only [hUpper, hLower, haLarge]

end QG.Scalar.Scattering
