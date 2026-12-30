import QG.Scalar.Fields.Newton.Cubic.ShortPathWaitPower
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre
import QG.Scalar.Dynamics.Einstein.Fluctuations.PlainOrdinary
import QG.Scalar.Dynamics.Einstein.Fluctuations.RapidJoint
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSuffixData

/-! Joint power bounds after the fitted ordinary displacement and dilation. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Measurements.Laboratory (jointLabelWeight)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)
open private shortPath_scaling_graph from QG.Scalar.Fields.Newton.Cubic.ShortPathWaitPower

set_option autoImplicit false

/-- The fitted displacement at unit strength sends jointly controlled
columns to columns with polynomial bounds at each joint power. -/
theorem fitted_displacement_powers {c : Constants} {x : Realized c} {S : Sectors x.H}
    {L : ℕ → ℝ} {v : ℕ → x.H.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : FittedCentre c L y)
    (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    PolynomialColumn (S.jointEnergy c.hbar 1) L
      (fun n => Radiation.fittedDisplacement (x := x) S (L n) 1 (y n) (v n)) := by
  intro m
  obtain ⟨B, _, hInput⟩ := hv m 1 zero_lt_one
  obtain ⟨C, hC, hOrd⟩ := ordinary_joint_power S c.quantum m
  refine ⟨((5 * m + 2 : ℕ) : ℝ), ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (4 * C),
    hL.eventually_ge_atTop B, hInput, hy.weight_size hL (m + 2) 1 zero_lt_one]
    with n hLn hLarge hB hGraph hSize
  have hLp := zero_lt_one.trans_le hLn
  let w := jointLabelWeight (m + 2)
  let g : Amp := (L n : ℂ) • toAmp c (y n)
  have hg : Amplitude g := amplitude_smul _ (hy.valid n)
  have hw : Amplitude (weightAmp w (toAmp c (y n))) := hy.weighted n (m + 2)
  have hWeight : weightAmp w g = (L n : ℂ) • weightAmp w (toAmp c (y n)) :=
    funext fun k => smul_comm (w k : ℂ) (L n : ℂ) (toAmp c (y n) k)
  have hWeighted : Amplitude (weightAmp w g) := hWeight ▸ amplitude_smul _ hw
  have hNorm : normAmp (weightAmp w g) ≤ (L n)^2 := by
    rw [← ampLp_norm hWeighted, hWeight, ampLp_smul _ hw, norm_smul, ampLp_norm hw,
      Complex.norm_real, Real.norm_of_nonneg hLp.le, pow_two]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using hSize) hLp.le
  have hCoeff : C * (1 + normAmp (weightAmp w g))^2 ≤ (L n)^5 := calc
    _ ≤ C * (2 * (L n)^2)^2 := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      refine pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _)) ?_ _
      rw [two_mul]
      exact add_le_add (one_le_pow₀ hLn) hNorm
    _ = (4 * C) * (L n)^4 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hLarge (pow_nonneg hLp.le 4)).trans_eq
      (pow_succ' (L n) 4).symm
  obtain ⟨q, hq, hqN⟩ := hGraph
  have hQ : ‖q‖ ≤ (L n)^2 := by
    rw [Real.rpow_one] at hqN
    rw [pow_two]
    exact hqN.trans (mul_le_mul_of_nonneg_right hB hLp.le)
  obtain ⟨z, hz, hzN⟩ := hOrd hg hWeighted hq
  rw [Radiation.fittedDisplacement_eq_soft S one_ne_zero, LinearIsometryEquiv.trans_apply]
  refine bound_enlarge (shortPath_scaling_graph S c.quantum hLn m hz) (hzN.trans ?_)
  calc
    _ ≤ ((L n)^5)^m * (L n)^2 :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg hC.le (sq_nonneg _)) hCoeff m) hQ
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add, Real.rpow_natCast]

end QG.Scalar.Dynamics.Einstein
