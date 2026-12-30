import QG.Canonical.BlackHoles.ClockChart
import QG.Scalar.BlackHoles.Records.Histories.Mesh

/-! An upper bound for the initial mass at a late band setting. -/

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Filter ScalarModel ScalarModel.BH

set_option autoImplicit false

/-- Bound the rounded initial mass uniformly in the mesh and nonnegative stopped price. -/
theorem eventually_entry :
    ∀ᶠ j : ℕ in atTop, ∀ t : ScalarModel.BH.IdleLaw.Setting, t.1 = j →
      t.2.1 ∈ Set.Icc (0.45 * r j) (2.1 * r j) →
      ∀ (d : IdleLaw.Mesh t) (z : ℝ), 0 ≤ z →
        IdleLaw.mass t (Driven.nearest
          ((t.2.1 - z - d.partner - IdleLaw.reserve t) / IdleLaw.spacing t))
          ≤ 2 * t.2.1 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [(tendsto_atTop.mp hr) ((Real.exp 1 + 2 * Real.pi + 1) / 0.45)]
    with j hj t _ hband d z hz
  have hlarge : Real.exp 1 + 2 * Real.pi + 1 ≤ t.2.1 := by
    have hscale := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.45)).mp hj
    linarith only [hscale, hband.1]
  have h₁ : 1 ≤ t.2.1 := by linarith only [hlarge, Real.exp_pos 1, Real.pi_pos]
  have hm : 0 < t.2.1 := zero_lt_one.trans_le h₁
  have hexp : Real.exp 1 ≤ t.2.1 := by linarith only [hlarge, Real.pi_pos]
  have hπ : 2 * Real.pi ≤ t.2.1 := by linarith only [hlarge, Real.exp_pos 1]
  have hlog : 1 ≤ Real.log t.2.1 := (Real.le_log_iff_exp_le hm).mpr hexp
  have hlen : 1 ≤ IdleLaw.length₂ t := one_le_pow₀ hlog
  have hdenom : t.2.1 ≤ t.2.1 * IdleLaw.length₂ t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlen hm.le
  have hdenom_pos := hm.trans_le hdenom
  have hspacing : 0 < IdleLaw.spacing t :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) hdenom_pos
  have hspacing_le : IdleLaw.spacing t ≤ 1 := by
    exact (div_le_one hdenom_pos).mpr (hπ.trans hdenom)
  have hpartner : 0 < d.partner := d.allowed.2.2.2.2.2.2.2.2.1
  have hreserve : 0 ≤ IdleLaw.reserve t := div_nonneg hm.le (Real.sqrt_nonneg _)
  let u := (t.2.1 - z - d.partner - IdleLaw.reserve t) / IdleLaw.spacing t
  have hu : u ≤ t.2.1 / IdleLaw.spacing t :=
    div_le_div_of_nonneg_right (by linarith only [hz, hpartner, hreserve]) hspacing.le
  have hindex : Driven.nearest u ≤ Driven.nearest (t.2.1 / IdleLaw.spacing t) := by
    unfold Driven.nearest
    exact Nat.ceil_mono (sub_le_sub_right hu _)
  have hround : (Driven.nearest (t.2.1 / IdleLaw.spacing t) : ℝ) ≤
      t.2.1 / IdleLaw.spacing t + 1 / 2 := by
    have h := Records.nearest _ (div_nonneg hm.le hspacing.le)
    linarith only [(abs_le.mp h).2]
  change (Driven.nearest u : ℝ) * IdleLaw.spacing t ≤ 2 * t.2.1
  calc
    _ ≤ (t.2.1 / IdleLaw.spacing t + 1 / 2) * IdleLaw.spacing t :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hindex).trans hround) hspacing.le
    _ = t.2.1 + IdleLaw.spacing t / 2 := by
      rw [add_mul, div_mul_cancel₀ _ hspacing.ne']
      ring
    _ ≤ _ := by linarith only [hspacing_le, h₁]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
