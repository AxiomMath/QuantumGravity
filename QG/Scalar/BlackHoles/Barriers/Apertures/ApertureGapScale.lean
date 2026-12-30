import QG.Canonical.BlackHoles.Aperture
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Transfer of the frozen aperture gap to the measured power difference. -/

noncomputable section

open Filter QG.ScalarModel.BH
open QG.Canonical.Aperture (GapBounds growth_pos)
open scoped Topology

namespace QG.Scalar.Barriers

private theorem gap_growth_le_log : ∀ᶠ R : ℝ in atTop, growth R ≤ 3 * Real.log R := by
  let a := Real.exp (Real.exp 1)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2:ℝ)] with R ha hR hlog
  have hR₀ : 0 < R := by linarith only [hR]
  have hl : 0 < Real.log (a+R) := by
    apply Real.log_pos
    have ha₀ : 0 < a := Real.exp_pos _
    linarith only [ha₀, hR]
  have hsq : a + R ≤ R^2 := by
    nlinarith only [ha, mul_nonneg (show 0 ≤ R-2 by linarith only [hR]) hR₀.le]
  have hlogsq := Real.log_le_log (by positivity : 0 < a+R) hsq
  rw [Real.log_pow] at hlogsq
  norm_num only [Nat.cast_ofNat] at hlogsq
  have hinner := Real.log_le_sub_one_of_pos hl
  change 2 + Real.log (Real.log (a+R)) ≤ 3 * Real.log R
  linarith only [hlogsq, hinner, hlog]

theorem aperture_growth_pow_small (n : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, (growth R)^n ≤ c*R^ε := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (n:ℝ) (s := ε) hε).bound
    (div_pos hc (by positivity : 0 < (3:ℝ)^n))
  filter_upwards [hsmall, gap_growth_le_log, eventually_ge_atTop (1:ℝ)] with R hlog hg hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hG := growth_pos hR₀.le
  have hpow : (growth R)^n ≤ (3 * Real.log R)^n := pow_le_pow_left₀ hG.le hg _
  have hLog₀ := Real.log_nonneg hR
  change ‖Real.log R ^ (n:ℝ)‖ ≤ (c/(3:ℝ)^n) * ‖R^ε‖ at hlog
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hLog₀ _),
    Real.norm_of_nonneg (Real.rpow_nonneg hR₀.le ε)] at hlog
  refine hpow.trans ?_
  rw [mul_pow]
  calc
    _ ≤ (3:ℝ)^n * (c/(3:ℝ)^n * R^ε) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by field_simp

private theorem gap_growth_power {c : ℝ} (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, (growth R)^18 ≤ c*R := by
  simpa only [Real.rpow_one] using aperture_growth_pow_small 18 hc one_pos

/-- The asymptotic measurement error fits inside half the frozen lower
bound, while the same upper constant applies to discrepancy and error. -/
theorem aperture_gap_scale {L ε : ℝ} (hL : 0 < L) (_hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ δ frozen actual : ℝ, 0 ≤ δ →
      L * R^(-2:ℤ) * (growth R)^(-18:ℤ) ≤ frozen →
      frozen ≤ 256 * R^(-2:ℤ) * δ + R^(-4+min ε 1) →
      |actual-frozen| ≤ R^(-4+min ε 1) →
      |actual-frozen| ≤ R^(-4+ε) ∧ GapBounds R δ ε (L/2) 256 actual := by
  filter_upwards [gap_growth_power (c := L/2) (by positivity), eventually_ge_atTop (1:ℝ)]
    with R hg hR
  intro δ frozen actual _ hlow hu herr
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hG := growth_pos hR₀.le
  have hminor : R^(-4+min ε 1) ≤ R^(-4+ε) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith only [min_le_left ε (1:ℝ)])
  have htail : R^(-4+min ε 1) ≤ (L/2) * R^(-2:ℤ) * (growth R)^(-18:ℤ) := calc
    _ ≤ R ^ (-3:ℝ) := Real.rpow_le_rpow_of_exponent_le hR
      (by linarith only [min_le_right ε (1:ℝ)])
    _ = (R^3)⁻¹ := by
      rw [Real.rpow_neg hR₀.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    _ ≤ _ := by
      simp only [zpow_neg]
      field_simp [hR₀.ne', hG.ne']
      linarith only [hg]
  have hfactor : R^(-4+ε) = R^(-2:ℤ) * R^(-2+ε) := by
    rw [show -4 + ε = (-2:ℝ) + (-2 + ε) by ring, Real.rpow_add hR₀,
      show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast]
  refine ⟨herr.trans hminor, ?_, ?_⟩
  · linarith only [hlow, htail, (abs_le.mp herr).1]
  · rw [mul_add, mul_assoc (256:ℝ) _ (R^(-2+ε)), ← hfactor]
    have hp := Real.rpow_nonneg hR₀.le (-4+ε)
    linarith only [hu, hminor, (abs_le.mp herr).2, hp]

end QG.Scalar.Barriers
