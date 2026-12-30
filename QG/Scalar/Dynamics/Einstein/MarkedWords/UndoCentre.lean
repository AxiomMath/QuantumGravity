import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre
import QG.Scalar.Dynamics.Einstein.Fluctuations.PlainOrdinary

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Measurements.Laboratory (jointLabelWeight)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)
open private shortPath_inverse_scaling_graph from QG.Scalar.Fields.Newton.Cubic.ShortPathWaitPower

set_option autoImplicit false

/-- Undoing the scaling and the fitted ordinary displacement preserves
polynomial control on every fixed joint graph order. -/
theorem PolynomialColumn.undo_centre {c : Constants} {H : Hilbert} {S : Sectors H}
    {L : ℕ → ℝ} {v : ℕ → H.E} {y : ℕ → Amp}
    (hv : PolynomialColumn (S.jointEnergy c.hbar 1) L v)
    (hL : Tendsto L atTop atTop) (hy : FittedCentre c L y) :
    PolynomialColumn (S.jointEnergy c.hbar 1) L (fun n =>
      (S.displacement (L n • toAmp c (y n))).symm ((S.scaling (L n)).symm (v n))) := by
  intro m
  obtain ⟨a, hInput⟩ := hv m
  obtain ⟨C, hC, hOrd⟩ := ordinary_joint_power S c.quantum m
  refine ⟨((5 * m + m : ℕ) : ℝ) + a, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (4 * C),
    hInput, hy.weight_size hL (m + 2) 1 zero_lt_one] with n hLn hLarge hGraph hSize
  have hLp := zero_lt_one.trans_le hLn
  let w := jointLabelWeight (m + 2)
  let g : Amp := (L n : ℂ) • toAmp c (y n)
  have hg : Amplitude g := amplitude_smul _ (hy.valid n)
  have hw : Amplitude (weightAmp w (toAmp c (y n))) := hy.weighted n (m + 2)
  have hWeight : weightAmp w (-g) = -(L n : ℂ) • weightAmp w (toAmp c (y n)) := by
    rw [show -g = -(L n : ℂ) • toAmp c (y n) from (neg_smul _ _).symm]
    exact funext fun k => smul_comm (w k : ℂ) (-(L n : ℂ)) (toAmp c (y n) k)
  have hWeighted : Amplitude (weightAmp w (-g)) := hWeight ▸ amplitude_smul _ hw
  have hNorm : normAmp (weightAmp w (-g)) ≤ (L n)^2 := by
    rw [← ampLp_norm hWeighted, hWeight, ampLp_smul _ hw, norm_smul, ampLp_norm hw,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg hLp.le, pow_two]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using hSize) hLp.le
  have hCoeff : C * (1 + normAmp (weightAmp w (-g)))^2 ≤ (L n)^5 := calc
    _ ≤ C * (2 * (L n)^2)^2 := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      refine pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _)) ?_ _
      rw [two_mul]
      exact add_le_add (one_le_pow₀ hLn) hNorm
    _ = (4 * C) * (L n)^4 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hLarge (pow_nonneg hLp.le 4)).trans_eq
      (pow_succ' (L n) 4).symm
  obtain ⟨q, hq, hqN⟩ := hGraph
  obtain ⟨z, hz, hzN⟩ := shortPath_inverse_scaling_graph S c.quantum hLn m hq
  have hZ : ‖z‖ ≤ (L n)^m * (L n)^a :=
    hzN.trans (mul_le_mul_of_nonneg_left hqN (pow_nonneg hLp.le _))
  change (S.jointEnergy c.hbar 1).graphBound m
    ((S.displacement g).symm ((S.scaling (L n)).symm (v n))) _
  rw [S.displacement_symm hg]
  refine bound_enlarge (hOrd (amplitude_neg hg) hWeighted hz) ?_
  calc
    _ ≤ ((L n)^5)^m * ((L n)^m * (L n)^a) :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg hC.le (sq_nonneg _)) hCoeff _) hZ
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_mul, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_add hLp]

end QG.Scalar.Dynamics.Einstein
