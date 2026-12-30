import QG.Scalar.Fields.Newton.Activation.NewtonActivationLeg
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLowerEdgeProfiles

/-! The first soft activation readings have a quantitative support radius. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields Scattering Canonical.CellRegion

set_option autoImplicit false

/-- With the strong profile zero, all seven activation coordinates vanish
outside the cutoff determined by the stage band and the Planck length. -/
theorem broad_trial_soft_cut (c : Constants) (F : Profiles) {j : ℕ} (hj : 3 ≤ j)
    {k : ℕ} (hk : 2 * bandScale j ^ 16 / c.length < (k : ℝ))
    (i : Fin 7) (x : Space3) (hx : x ∉ Metric.ball (0 : Space3) (k : ℝ)) :
    newtonActivationLeg c F j 1 (fun _ => 0) i x = 0 := by
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hxNorm : (k : ℝ) ≤ ‖x‖ := le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h)
  have hOutside : 2 * bandScale j ^ 16 < omega c 1 x := by
    simpa only [omega, one_mul, mul_comm c.length ‖x‖] using
      ((div_lt_iff₀ hLength).mp hk).trans_le (mul_le_mul_of_nonneg_right hxNorm hLength.le)
  have hBandNonneg : 0 ≤ bandScale j ^ 16 := by positivity
  have hω : bandScale j ^ 16 < omega c 1 x :=
    (by linarith only [hBandNonneg] : bandScale j ^ 16 ≤ 2 * bandScale j ^ 16).trans_lt hOutside
  have hjOne : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hRootBand : (j : ℝ) ^ (3 / 4 : ℝ) ≤ bandScale j := by
    unfold bandScale
    exact (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _)
  have hBandOne : 1 ≤ bandScale j := Real.one_le_exp (by positivity)
  have hjBand : (j : ℝ) ≤ bandScale j ^ 16 := by
    calc
      (j : ℝ) = (j : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (j : ℝ) ^ ((3 / 4 : ℝ) * ((2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hjOne (by norm_num)
      _ = ((j : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := Real.rpow_mul_natCast (zero_le_one.trans hjOne) _ _
      _ ≤ bandScale j ^ 2 := pow_le_pow_left₀ (by positivity) hRootBand 2
      _ ≤ bandScale j ^ 16 := pow_le_pow_right₀ hBandOne (by decide)
  have hLambda : F.lambda j (omega c 1 x) = 0 := by
    by_contra hn
    have hSupport := F.lambdaSupport j hj (subset_tsupport _ (Function.mem_support.mpr hn))
    exact (not_lt_of_ge (hjBand.trans hω.le)) hSupport.2
  have hTheta : theta F j (omega c 1 x) = 0 := by
    rw [← trialThetaAtLowerEdge_one F hj]
    by_contra hn
    have hSupport := trialThetaAtLowerEdge_support F hj le_rfl
      (subset_tsupport _ (Function.mem_support.mpr hn))
    exact (not_le_of_gt hω) hSupport.2
  unfold newtonActivationLeg
  dsimp only
  rw [hLambda, hTheta]
  fin_cases i <;> simp

end QG.Scalar.Dynamics.Radiation
